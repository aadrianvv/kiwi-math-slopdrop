# A linear Hausdorff dimension bound for low-density Erdős–Kalmár bases

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r222.md)

**Statement.** For a real number $`b>1`$ let

```math
S_b=\{p+\lfloor b^k\rfloor:p\ \text{prime},\ k\ge0\},\qquad
\rho(b)=\liminf_{X\to\infty}\frac{|S_b\cap[1,X]|}{X}.
```

**Theorem.** There is an absolute constant $`C`$ such that

```math
\dim_H\{b>1:(1+\log b)\rho(b)\le\delta\}\le C\delta
\qquad(0<\delta\le1).
```

This is a quantitative partial result on [Erdős #244](https://www.erdosproblems.com/244). It does **not** prove positive lower density for every base or the existence of natural density.

## Prior work and what is new

[Erdős (1961), p. 230, item 14](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=10), records Kalmár's question, which we read in the lower-density sense as in [Ding, *On two Romanoff type problems of Erdős*, Theorem 1.1](https://arxiv.org/pdf/2503.22700v6#page=2). Ding gives an explicit positive lower bound for Lebesgue-almost every base. The estimate here does not recover his numerical bound.

The [1 December 2026 notes in Cinna Davis's research collection](https://github.com/1337isnot1337/solved-conjectures/issues/1221#issuecomment-7329200338) already give [Hausdorff dimension zero when $`\rho(b)=0`$](https://github.com/1337isnot1337/solved-conjectures/blob/e7e1a04a71323cbc2a34c1298125ffe02beaf003/research/erdos-244-kalmar/exceptional-dimension.md). The [inverse-cover argument](https://github.com/1337isnot1337/solved-conjectures/blob/5b03cbbb5c5a1d0cda88f2fb2913ba3d251ce61b/research/erdos-244-kalmar/inverse-cover.md) includes the short-divisor truncation and a weighted prime-pair estimate. The [divisor-energy note](https://github.com/1337isnot1337/solved-conjectures/blob/160565cd317aa5ecdbaedddbd8e6870e3b898a45/research/erdos-244-kalmar/divisor-energy.md), also dated [1 December](https://github.com/1337isnot1337/solved-conjectures/issues/1221#issuecomment-7329456020), includes the minimizing quadratic form, its first-variation inequality at each exponent and a bound on the number of exceptions. Sections 1–2 give the versions needed here, with explicit dependence on the base interval. We claim none of those ingredients or the zero-density corollary as new.

The refinement in §3 is to **sum weights over all permitted paths** instead of rounding a fractional cover and encoding a single path of jumps. Each terminal floor pays a definite total incoming weight. Discounting jumps by their length bounds the outgoing weight at every step. This gives a bound linear in the positive threshold $`\delta`$, with an absolute constant after normalization by $`1+\log b`$.

We work first on $`[u,v]`$ with $`u=2^j,\ v=2^{j+1}`$ for an arbitrary fixed integer $`j\ge1`$. Write $`a=1+\log v`$, so $`a\asymp\log u\asymp\log v`$ with absolute constants. All implied constants are absolute unless indicated; how large $`N`$ needs to be may depend on $`v`$.

## 1. A uniform truncation

For a nonzero integer $`h`$ put $`W(h)=\prod_{p\mid h}(1+1/p)`$. For $`N`$ large put $`Q=\lfloor N^{1/4}\rfloor`$. Uniformly for $`1\le |h|\le v^N`$,

```math
W(h)\ll\sum_{\substack{d\le Q\\d\mid h}}\frac1d.
\qquad\text{(1)}
```

Indeed, choose a fixed sufficiently small $`\gamma>0`$ and put $`y=N^\gamma`$. Among primes dividing $`h`$, those above $`N`$ have total reciprocal sum at most $`\log v/\log N`$, at most one for large $`N`$, since their number is at most $`N\log v/\log N`$. Those between $`y`$ and $`N`$ have bounded reciprocal sum by Mertens' estimate. Thus we need only the product over $`p\le y`$ dividing $`h`$.

Take the random divisor $`D`$ which includes each of those small primes independently with probability $`1/(p+1)`$. Its law on the possible squarefree divisors is proportional to $`1/D`$. We have

```math
\mathbb E\log D\le\sum_{p\le y}\frac{\log p}{p}
=\log y+O(1)\le \tfrac12\log Q
```

for large $`N`$ if, for example, $`\gamma=1/16`$. Hence at least half the small-prime product comes from divisors at most $`Q`$, proving (1).

## 2. A low-density base has few light indices

Fix $`b\in[u,v]`$. For a large $`X`$ take $`N=\lfloor\log_v(X/2)\rfloor`$, $`K=\lceil\sqrt N\rceil`$ and $`I=[K,N]\cap\mathbb Z`$. Then $`\log X\asymp aN`$. The integers $`x_k=\lfloor b^k\rfloor`$ for $`k\in I`$ are distinct and at most $`X/2`$. Let $`d_0=\lceil v\rceil`$.

For a probability vector $`w=(w_k)_{k\in I}`$ define the weighted residue table and its energy by

```math
\begin{aligned}
\mu_d(r)&=\sum_{\substack{k\in I\\x_k\equiv r\bmod d}}w_k
\qquad(d_0\le d\le Q,\ r\bmod d),\\
L(w)&=aN\sum_{k\in I}w_k^2+
\sum_{d_0\le d\le Q}\frac{1}{d}\sum_{r\bmod d}\mu_d(r)^2.
\end{aligned}
```

In particular $`\sum_{r\bmod d}\mu_d(r)=1`$. We claim

```math
\frac{|S_b\cap[1,X]|}{X}\gg\frac{1}{a+L(w)}.
\qquad\text{(2)}
```

Indeed, let $`R(n)`$ be the sum of $`w_k`$ over representations $`n=p+x_k`$ with $`p\le X/2`$ prime and $`k\in I`$. By the prime number theorem $`\sum_n R(n)\gg X/\log X`$. For the second moment, the diagonal contributes at most $`O((X/\log X)\sum_k w_k^2)`$. The standard Selberg upper-bound sieve for prime pairs, in the form of [Ding, Lemma 2.3](https://arxiv.org/pdf/2503.22700v6#page=6), bounds the off-diagonal contribution by

```math
\ll \frac{X}{(\log X)^2}\sum_{\substack{k,h\in I\\k\ne h}}w_k w_h W(x_k-x_h)
\ll \frac{X}{(\log X)^2}
\left(a+\sum_{d_0\le d\le Q}\frac{1}{d}\sum_{r\bmod d}\mu_d(r)^2\right).
```

The last inequality uses (1), charging $`d<d_0`$ trivially by $`\sum_{d<d_0}1/d\ll a`$ and allowing all pairs at the other moduli. Thus $`\sum_n R(n)^2\ll X(a+L(w))/(\log X)^2`$, which proves (2) by Cauchy–Schwarz on the support of $`R`$.

Choose $`w`$ minimizing $`L`$ on the compact probability simplex. For each $`k\in I`$ the derivative at $`s=0`$ of $`L((1-s)w+s e_k)`$ is nonnegative, where $`e_k`$ is the point mass at $`k`$. Dividing that derivative by two gives exactly the left-hand side below minus $`L(w)`$, so

```math
aN w_k+\sum_{d_0\le d\le Q}\frac{\mu_d(x_k)}{d}\ \ge\ L(w)
\quad(k\in I).
```

Here and below the tables are extended periodically in their second variable. Round entries upwards:

```math
\nu_d(r)=\lceil N\mu_d(r)\rceil/N,\qquad
E_k=\sum_{d_0\le d\le Q}\frac{\nu_d(x_k)}{d}.
```

Each table entry belongs to $`\{0,1/N,\ldots,1\}`$, and $`\sum_{r\bmod d}\nu_d(r)\le1+d/N\le2`$. If $`L(w)\ge 2t>0`$, then every **light** index, meaning $`k\in I`$ with $`E_k\le t`$, has $`aNw_k\ge t`$. Thus at most $`aN/t`$ indices are light.

## 3. Weighted counting of floor sequences

For fixed $`N`$, $`t>0`$ and $`0\le f\le1`$ let $`B_N(t,f)`$ be the set of bases in $`[u,v]`$ for which **some** table $`\nu`$ on this grid with each row sum at most two gives at most $`fN`$ light indices. We claim that $`B_N(t,f)`$ is covered by at most

```math
\exp\!\left(C a(1/t+f)N+o_v(N)\right)
\qquad\text{(3)}
```

intervals of length at most $`1/(Nu^{N-1})`$. Here $`C`$ is absolute; the error is independent of $`t,f`$.

The table has at most

```math
(N+1)^{\sum_{d\le Q}d}=\exp(o(N))
```

possibilities, since each entry is an exact multiple of $`1/N`$. Fix a possible table. We use states $`(k,x)`$ representing integer floor values. For each modulus $`d_0\le d\le Q`$ set

```math
\ell_d=\lfloor\log_v d\rfloor,\qquad J=\lfloor\log_v Q\rfloor .
```

For large $`N`$, $`1\le\ell_d\le J<K/2`$. Allow starting states at any $`K-J\le i<K`$ with $`0\le x\le v^i`$; there are $`\exp(o_v(N))`$ of them. Every subsequent state has index in $`[K,N]`$.

A step from $`(i,x)`$ to $`(k,y)`$ is allowed only if some $`c\in[u,v]`$ gives $`\lfloor c^i\rfloor=x`$ and $`\lfloor c^k\rfloor=y`$. We do not require the same $`c`$ for successive steps when counting upper bounds. The steps have the following labels and weights, with different labels counted separately even for identical endpoints:

* A single step, $`k=i+1`$, has weight $`\eta=1/(16(v+1))`$.
* A step of label $`d`$, $`k=i+\ell_d`$, has weight $`\nu_d(y)/(dt)`$.

For fixed $`(i,x)`$ and $`k-i=\ell\le J`$, the possible real values $`c^k`$ lie in an interval of length at most $`2v^\ell`$. Indeed $`c^i`$ ranges over an interval of length at most one, and the derivative of $`z\mapsto z^{k/i}`$ there, restricted to $`u^i\le z\le v^i`$, is at most $`(k/i)v^\ell\le2v^\ell`$ for large $`N`$. Thus at most $`2v+2`$ integer endpoints occur for a single step, and for label $`d`$ each residue modulo $`d`$ occurs at most four times since $`v^{\ell_d}\le d`$. Thus the single steps from any state have total weight at most $`1/4`$. For each label $`d`$ the total outgoing weight is at most $`8/(dt)`$ by the row sum bound.

Discount every step of length $`\ell`$ by the further factor $`e^{-\lambda\ell}`$. Then the total discounted weight leaving a state is bounded by

```math
\tfrac14+\frac8t\sum_{d_0\le d\le Q}\frac{e^{-\lambda\ell_d}}{d}
\le \tfrac14+\frac{8a}{t}\sum_{\ell=1}^\infty e^{-\lambda\ell}
\le \tfrac14+\frac{8a}{t\lambda},
```

using $`\sum_{v^\ell\le d<v^{\ell+1}}1/d\le1+\log v=a`$. Take $`\lambda=16a/t`$ to make this at most one. For each starting state the sum of discounted product weights of all paths ending at index $`N`$ is at most one, by backward induction, with terminal value one. Removing the discount multiplies each path weight by at most $`e^{\lambda N}`$, because its lengths telescope. Summing also over starting states, the total original path weight is at most $`\exp(\lambda N+o_v(N))`$.

Conversely, take $`b\in B_N(t,f)`$ with the fixed table. Starting from its terminal state $`(N,x_N)`$, follow its actual floor values **backwards**. At a light index use the single step; at any other index $`k\ge K`$ admit every modulus label $`d`$ with the predecessor at $`k-\ell_d`$. The weights of these alternatives sum to $`E_k/t>1`$. All jumps are positive, and the first predecessor below $`K`$ is among the allowed starting states. The sum of product weights of these actual paths is at least $`\eta^{fN}`$: after replacing the single-step weights by one, the sum is at least one by induction, and restoring them costs at most $`fN`$ factors of $`\eta`$ per path.

It suffices to take one such base for each different terminal integer. The path families for different terminal integers are disjoint. The upper and lower weight bounds thus give at most $`\exp((16a/t+f\log(1/\eta))N+o_v(N))`$ terminal integers for the fixed table. Summing over tables preserves this bound. Each fixed value of $`\lfloor b^N\rfloor`$ restricts $`b\in[u,v]`$ to an interval of length at most $`1/(Nu^{N-1})`$ by the mean value theorem. Since $`\log(1/\eta)\ll a`$, this proves (3).

## 4. Hausdorff bound

It suffices to treat $`\delta>0`$ smaller than a fixed absolute constant, since otherwise the dimension bound is trivial on enlarging $`C`$. If $`(1+\log b)\rho(b)\le\delta`$ with $`b\in[u,v]`$, then arbitrarily large $`X`$ have representable proportion at most $`2\delta/(1+\log b)\ll\delta/a`$. For each such $`X`$, (2) forces $`a+L(w)\gg a/\delta`$ for the minimizing weights, so for a sufficiently small absolute $`c>0`$ we have $`L(w)\ge 2t`$ with $`t=ca/\delta`$. The base therefore belongs to $`B_N(t,f)`$ for infinitely many $`N`$, with $`f=a/t=\delta/c\le1`$. No rate of convergence to the lower density is needed.

By (3) the sum over $`N`$ of the $`s`$-costs of these covers converges whenever

```math
s\log u>C a(1/t+f).
```

The limsup set thus has dimension at most $`Ca(1/t+f)/\log u\ll\delta`$. Taking the countable union gives the assertion for all $`b\ge2`$.

Finally each $`1<b<2`$ has some integer $`m\ge1`$ with $`2\le b^m<4`$. Since $`S_{b^m}\subseteq S_b`$, if $`(1+\log b)\rho(b)\le\delta`$, then $`(1+\log b^m)\rho(b^m)\le(1+\log 4)\delta`$. The map $`y\mapsto y^{1/m}`$ is Lipschitz on $`[2,4]`$. Taking the countable union of these images proves the asserted bound on $`(1,2)`$ as well.
