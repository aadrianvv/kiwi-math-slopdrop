# The normal order and limiting law of coprime consecutive divisors

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r297.md)

Write $`\omega(n)`$ for the number of distinct prime factors of $`n`$. Let $`1=d_1<\cdots<d_{\tau(n)}=n`$ be the positive divisors of $`n`$. Set

```math
F(n)=\#\{1\le j<\tau(n):(d_j,d_{j+1})=1\}.
```

**Theorem.** For $`n`$ uniform on $`2,\ldots,N`$,

```math
\frac{F(n)\log n}{3^{\omega(n)}}\ \Longrightarrow\
R(V)\,f(\mathbf x)\,L(V),
\qquad\text{(1)}
```

with an almost surely strictly positive finite right side defined below. In particular

```math
F(n)=(\log n)^{\log 3-1+o(1)}
```

on a set of natural density one. In fact $`\log F(n)=\omega(n)\log 3-\log\log n+O_{\mathbb P}(1)`$, giving a standard normal limit for $`\log F(n)`$ after centering by $`(\log 3-1)\log\log n`$ and scaling by $`(\log 3)\sqrt{\log\log n}`$, by Erdős–Kac.

## Prior work and what is new

[Erdős and Tenenbaum, *Sur les fonctions arithmétiques liées aux diviseurs consécutifs*, J. Number Theory 31 (1989), p. 288, (1.12)](https://tenenb.perso.math.cnrs.fr/PPP/div-consec.pdf#page=4) gave lower and upper normal exponents $`\log 3-1`$ and $`\log 2-1/2`$, noting the difficulty of even predicting the exact value. Their Theorem 3 gives the first exponent for a **weighted** sum of the coprime gaps. Here we treat the unweighted count. This is not the separate extremal question about $`g(k)`$ in [Erdős problem 1100](https://www.erdosproblems.com/1100).

The macroscopic prime sizes here are related to the classical Poisson–Dirichlet limit of Billingsley (see [Arratia–Kochman](https://arxiv.org/abs/1401.1553)). We obtain the required joint local laws directly. [Raouj, Stef and Tenenbaum (2011), (1.2) and Corollary 1.5](https://tenenb.perso.math.cnrs.fr/PPP/RST.pdf#page=2) estimate the number of close pairs without the adjacency requirement. [Mao–Song](https://arxiv.org/abs/2609.22296) study the normal exponents for clusters of close divisors. Here both coprimality and adjacency are required. The result gives a limiting distribution on normalizing by the actual prime count, not just a bound on the logarithmic scale. It does not evaluate the arithmetic mean or a maximum.

The logarithms are natural. The new factor $`L`$ accounts for **adjacency**. At fixed gap, a potential intermediate divisor almost always agrees, at every sufficiently large prime, with one endpoint. Both this assertion and the disposal of large gaps are in the normalized counting sense, not simultaneous assertions about all gaps of a typical integer.

## 1. The factors in (1)

The appendix proves the input about the continuous process used below. We recall precisely what is needed. Take independent Poisson counts $`Z_\ell`$ of mean one in the shells

```math
(e^{-\ell-1},e^{-\ell}],\qquad \ell=0,1,\ldots,
```

and independent labels in each shell of density $`dx/x`$, ordered by increasing shell index and in sampling order within shells. To obtain the pinned probability law $`Q`$, integrate all labels but the first, solve $`x_1=1-\sum_{i\ge2} x_i`$, weight by $`1/x_1`$ if the solution lies in its prescribed shell (zero otherwise), and multiply by $`e^\gamma`$, where $`\gamma`$ is Euler's constant. Write $`\mathbf x=(x_i)`$, let $`\ell_i`$ be the shell of $`x_i`$, and put $`K_j=\sum_{\ell<j}Z_\ell`$. On

```math
\mathcal G_C:\quad a j-C\le K_j\le 2j+C\quad(j\ge1),\qquad a=0.98,
\qquad\text{(2)}
```

the functions

```math
\frac1h\Pr_\sigma(0<\textstyle\sum_i\sigma_i x_i\le h),\qquad h\downarrow0,
```

with independent uniform ternary signs $`\sigma_i\in\{-1,0,1\}`$, converge in $`L^2(Q|_{\mathcal G_C})`$ to $`f(\mathbf x)`$. These limits agree as $`C`$ increases, $`\mathcal G_C`$ exhausts full mass, and $`0<f<\infty`$ almost surely. The moment integration formula for this input is recalled in Section 3 below. No assertion about a limiting process of closest arithmetic divisor ratios is assumed.

Independently of $`\mathbf x`$, use independent geometric variables $`V=(V_p)_p`$ indexed by primes, $`\Pr(V_p\ge h)=p^{-h}`$ for integers $`h\ge0`$. Let

```math
R(V)=\prod_{p:V_p\ge2}\frac{2V_p+1}{3}.
```

Only finitely many factors occur almost surely. Conditional on $`V`$, choose independent uniform integers $`s_p\in[-V_p,V_p]`$. Two endpoint vectors have exponents

```math
D_p=(-s_p)_+,\qquad E_p=(s_p)_+ .
```

A modification of an endpoint replaces finitely many exponents by any values in $`[0,V_p]\cap\mathbb Z`$. Its logarithmic displacement is the sum of the changes times $`\log p`$. For $`H\ge1`$, define $`b_H=b_H(V,s)`$ to be the least of

* the positive displacements from $`D`$ using only primes with $`\log p\le H`$;
* the absolute values of the negative displacements from $`E`$ using only these primes.

Use $`+\infty`$ for an empty minimum. Define

```math
b_\infty=\lim_{H\to\infty} b_H,\qquad
L(V)=\mathbb E_s b_\infty,\qquad
L_{T,H}(V)=\mathbb E_s\min(T,b_H).
\qquad\text{(3)}
```

There are no infinite products defining the two endpoints; only finite modifications are used. The same notation for finite integer valuations has the evident meaning. Given the signs for an integer $`n`$, form the coprime divisors $`d,e`$ with these exponents. Put $`u=\log(e/d)`$. If $`u>0`$, the absence of an intermediate divisor obtained by a modification up to $`H`$ from **either** endpoint is exactly $`u\le b_H`$. Equality is allowed because the gap is open.

We prove that $`0<L(V)<\infty`$ almost surely. For $`z\ge1`$, the event $`b_\infty>z`$ forces $`D_p=V_p`$ whenever $`\log p\le z`$, since otherwise $`D_p`$ can be increased by one. Its conditional probability is at most $`3^{-\#\{p:V_p>0,\ \log p\le z\}}`$. By Mertens and a Chernoff bound at $`z=e^m`$, followed by Borel–Cantelli and monotonicity, the count is $`\log z+o(\log z)`$ almost surely. Since $`\log 3>1`$, the conditional expectation is finite.

For positivity, we show that for each fixed $`T>0`$ almost surely only finitely many modifications from either endpoint have nonzero absolute displacement at most $`T`$. Among primes with $`e^m<\log p\le e^{m+1}`$, the geometric exponents can be coupled to independent Poisson multiplicities of means $`1/p`$ with total mismatch probability $`O(\sum p^{-2})`$ over that shell, by comparing probabilities of $`0,1,\ge2`$. This is summable over the shells, as are the probabilities of repeats. Hence it suffices to handle the model with any fixed finite initial segment of exact exponents and all later shells Poisson with a ternary sign per label: the original and coupled configurations agree eventually, and one can take the countable union over starting shells. More explicitly, for each starting shell keep the original earlier exponents and signs, use the Poisson suffix with independent ternary signs, coupling signs on agreement, and restrict to the event of agreement and no repeats on that suffix **after** proving the almost sure assertion there.

Given the Poisson counts, labels in a shell are independent with weights proportional to $`1/p`$, and their logarithms lie in any interval of length $`2T`$ with probability $`O_T(e^{-m})`$ by the prime number theorem and partial summation. Almost surely the number of labels through shell $`m`$ is at most $`A(m+1)+O(1)`$ with $`A=1.1`$, since the shell means tend to one. Given the counts and signs, modifications whose last changed label is in this shell number at most a random constant times $`2^{A(m+1)}`$ (including all choices on the fixed initial segment). For each choice, condition on all labels except that last one; its change coefficient is nonzero. The resulting probability bound is summable over $`m`$ since $`A\log 2<1`$. This proves the assertion by Borel–Cantelli. Nontrivial modifications have nonzero displacement in the actual model by prime factorization. It follows that $`b_\infty>0`$ almost surely. We will also use the consequence

```math
\Pr_{V,s}\big(\text{a modification from either endpoint of absolute displacement in }(0,T]
\text{ changes some prime with }\log p>H\big)\longrightarrow0
\qquad\text{(4)}
```

as $`H\to\infty`$, for fixed $`T`$.

## 2. Exact sampling and pivot bounds

Write $`X=\log N`$, $`t=\log X`$, $`B=\lfloor\log(X/t^3)\rfloor`$, $`Y=\exp(Xe^{-B})`$, so $`t^3\le\log Y<et^3`$. Sample

```math
D=\prod_{p\le Y} p^{V_p}
```

(the letter $`D`$ without a subscript now denotes the small part of the integer, not an endpoint). Independently sample Poisson multiplicities with means $`1/p`$ on $`Y<p\le N`$ and write $`\mathcal D`$ for no repeats. Group their normalized labels $`x_i=(\log p_i)/X`$ into the shells in Section 1, $`0\le\ell<B`$, with count notation $`Z_\ell,K_j`$ now used also for the finite model and $`k=K_B`$. Put

```math
U=X(1-\textstyle\sum_{i\le k}x_i)-\log D,\qquad
W=Xe^{-U}1_{\{U\ge0\}},\qquad
c_N=\frac{\exp(\sum_{Y<p\le N}1/p)}{X\prod_{p\le Y}(1-1/p)}.
```

Weighting by $`c_N W1_{\mathcal D}`$ gives each integer $`D\prod_i p_i\le N`$ squarefree above $`Y`$ mass exactly $`1/N`$: its unweighted probability equals $`\prod_{p\le Y}(1-1/p)\exp(-\sum_{Y<p\le N}1/p)/n`$. The omitted integer mass is at most $`\sum_{p>Y}p^{-2}=o(1)`$, and $`c_N\to e^\gamma`$ by Mertens' theorem. Write $`\mathbb E`$ for the unweighted model expectation and put

```math
\mathcal A_C=\{\mathcal G_C\text{ for }1\le j\le B,\quad
\log D\le t^5,\quad R_D:=R((\nu_p(D))_p)\le C\}.
\qquad\text{(5)}
```

All restrictions in (5) depend only on counts and the small part.

Classical PNT with de la Vallée Poussin remainder and partial summation give
$`\sum_{p\le\exp z}1/p=\log z+c_0+O(e^{-c\sqrt z})`$. Thus each shell mean differs from 1 by $`O(e^{-c' t^{3/2}})`$, and given the counts the independent label distributions have interval discrepancy $`O(e^{-c't^{3/2}})`$ from $`dx/x`$ in their respective shells.

We give the pivot estimate used below. Consider columns $`(1,\sigma_{1i},\ldots,\sigma_{ri})^t`$ with $`r\le2`$ and ternary entries, and select the first column and then each first column raising the rank. Call their indices $`1=i_0<i_1<\cdots<i_q`$. For sign forms $`\sum_i\sigma_{ji}x_i`$ lying in prescribed intervals of widths at most $`h`$, the expectation over these pivot labels only, with weight $`W`$, is at most

```math
O_r\left(h^q\prod_{j=0}^q e^{\ell_{i_j}+1}\right)
+O_r(Xe^{-c't^{3/2}}).
\qquad\text{(6)}
```

Indeed take a nonsingular minor on the pivot columns using the total row of ones and $`q`$ of the sign rows. Replace the pivot laws by the continuous shell densities, one at a time: in each variable the constraints are intervals, and the weight has total variation $`O(X)`$ including its cutoff. For the continuous integral the change to these $`q+1`$ forms has determinant of absolute value at least one, and the integral of $`W`$ in the total coordinate alone is one. The same bound works with constants depending on a polynomial test in finitely many point coordinates on a bounded domain, by the same variation estimate. In particular, with $`r=0`$ and (5), $`\mathbb E[W\mid D,(Z_\ell)]\ll_C1`$, since $`\ell_i\le(i+C)/a`$ by (2).

When all signs are independent uniform ternary, a fixed schedule of pivots has probability at most

```math
3^{-\sum_{j=1}^q(i_j-1-j)-(r-q)(k-1-q)}.
\qquad\text{(7)}
```

At rank $`p`$, the affine slice at leading coordinate one has dimension $`p-1`$ and projects injectively to $`p-1`$ sign coordinates, so the probability of not increasing rank is at most $`3^{-(r+1-p)}`$. Multiplying over skipped columns gives (7).

## 3. Compact gaps with a finite adjacency test

Conditionally on $`n`$, sample independent uniform signs in each integer range $`[-\nu_p(n),\nu_p(n)]`$ as in Section 1. For fixed $`T,H\ge1`$, let

```math
Z_N(T,H)=X\,\Pr_s(0<u\le\min(T,b_H)\mid n).
```

We claim, jointly with the indicated factor,

```math
(R_D,Z_N(T,H))\Longrightarrow (R(V),f(\mathbf x)L_{T,H}(V)).
\qquad\text{(8)}
```

Here and below variables on the omitted $`o(1)`$ set may be defined arbitrarily.

First use the finite measure with density $`c_NW1_{\mathcal D}1_{\mathcal A_C}`$. For $`r=0,1,2`$ and bounded continuous cylinder tests $`g`$ of the environment $`(\mathbf x,R_D,L_{T,H}((\nu_p(D))_p))`$, the integral of $`g Z_N(T,H)^r`$ converges to

```math
\mathbb E_{Q,V}\!\left[1_{\mathcal G_C}1_{\{R(V)\le C\}}\,
g(\mathbf x,R(V),L_{T,H}(V))
\left(f(\mathbf x)L_{T,H}(V)\right)^r\right].
\qquad\text{(9)}
```

Pad finite sequences by zeros. To check (9), use $`r`$ independent assignment rows, including small signs, and multiply by $`X^r`$. On all sufficiently large $`N`$, $`\log Y\ge H`$, so the interval length for row $`j`$ is $`b_j=\min(T,b_H)`$ evaluated from that row's small signs. Its constraint on the high signed form has width $`b_j/X`$ with a displacement bounded by $`(\log D)/X`$.

By (6)–(7) the contribution for each schedule, apart from negligible discrepancy errors, is bounded by

```math
O_{C,T}\left((X/3^k)^{r-q}
\exp\left[-(\log 3-1/a)\sum_{j=1}^q i_j\right]\right).
\qquad\text{(10)}
```

This is summable over pivot indices since $`a\log 3>1`$, and rank-deficient contributions tend to zero as $`k\ge aB-C`$. The discrepancy error even multiplied by $`X^r`$ tends to zero and is averaged over schedules. The no-repeat restriction can be omitted in the full-rank calculation: its complement has conditional probability $`O(k^2/Y)`$ by the maximum atom bound, negligible even times $`X^{r+1}`$ on (5).

Restricting full-rank pivots to bounded indices, replace the pivot distributions by the continuous ones as in (6), first for polynomial cylinder tests, then by uniform approximation using (10). Change variables in the pivots to $`U`$ and the actual log ratios $`y_j\in(0,b_j]`$. The Jacobian cancels $`X^{r+1}`$ up to the determinant of the pivot matrix. In the limit the pivot solution is at total one and signed sums zero, since $`\log D\le t^5=o(X)`$. The integrand apart from $`e^{-U}dU\,dy_1\cdots dy_r`$ and the test becomes

```math
\frac{1}{|\det(w_{i_0},\ldots,w_{i_r})|}
\prod_{j=0}^r\frac{1_{\{x_{i_j}\text{ in its shell}\}}}{x_{i_j}},
\qquad w_i=(1,\sigma_{1i},\ldots,\sigma_{ri})^t.
\qquad\text{(11)}
```

The $`U`$ integral on $`[0,\infty)`$ is one, and averaging the lengths $`\prod_j b_j`$ over the independent small signs gives $`L_{T,H}(V)^r`$. The average of (11) in the high signs and nonpivot coordinates, with the counts and $`e^\gamma`$, is exactly the pinned $`r`$th moment formula for $`f`$ in Appendix A.3: the same Jacobian is obtained by averaging the signed constraints over $`(0,h]`$ and taking $`h\downarrow0`$.

For clarity on convergence, couple the count vector to the first $`B`$ independent mean-one counts with error $`O(B e^{-c't^{3/2}})`$ by a common Poisson part, permissible by the uniform integral bound (10). Use the infinite geometric sequence for $`D`$; $`R_D=R(V)`$ eventually almost surely, and $`\Pr(\log D>t^5)=o(1)`$ since $`\mathbb E\log D=O(t^3)`$. The finite conditions (2) decrease to their infinite version. With common signs and nonpivot quantiles, each fixed nonpivot label converges almost surely, and (2) bounds the tails of all sums from shell $`m`$ onwards by $`O_C((m+1)e^{-m})`$. In the limit every ternary pattern occurs infinitely often, so nonpivot columns still span the whole space. Each solved pivot varies nontrivially with some independent continuous nonpivot and hence avoids shell boundaries almost surely. This gives dominated convergence for bounded pivot indices; remove the index restriction by (10). These details also apply for $`r=0`$ and establish (9).

To deduce convergence from (9), approximate $`f(\mathbf x)L_{T,H}(V)`$ in $`L^2`$ of the restricted limiting environment by continuous cylinder functions $`g`$. The integral of $`(Z_N(T,H)-g)^2`$ converges by the three cases of (9) to the corresponding squared error. Bounded Lipschitz test functions of $`(R_D,Z_N(T,H))`$ then give the claimed convergence on this restriction. Its mass tends to one as $`C\to\infty`$ by (9) at $`r=0`$, proving (8) and allowing the same restriction in all subsequent estimates.

## 4. Typical counts from the opposite end

We need one more count restriction. For $`1\le z\le X`$ count present primes with $`\log p\le z`$, using the actual small part and counting high labels with multiplicity. Require

```math
a\log z-C'\le \#\{\text{such primes or labels}\}\le A\log z+C',
\qquad A=1.1,
\qquad\text{(12)}
```

only at the following thresholds: $`z=e^m\le\log Y`$ for integers $`m\ge0`$, and $`z=Xe^{-\ell}`$ for $`0\le\ell\le B`$. These restrictions depend only on $`D`$ and the high counts. At each threshold the unweighted count is a sum of independent Bernoulli and Poisson variables of total mean $`\log z+O(1)`$ by Mertens. The exponential moment bound $`\mathbb E e^{vS}\le \exp((e^v-1)\mathbb E S)`$ for either sign of $`v`$ and small fixed $`|v|`$ shows the failure probability is $`O(e^{-c(C'+\log z)})`$. Summing gives $`O(e^{-c C'})`$. On (5) the integral of $`W`$ given $`D`$ and the counts is $`O_C(1)`$ by (6), so (12) costs arbitrarily little weighted mass by choosing $`C'`$ large after $`C`$. We use both restrictions, denoting them jointly by $`\mathcal B`$. On them

```math
\tau(D)\ll_C 2^{\omega(D)}
\qquad\text{(13)}
```

since for integer $`h\ge1`$, $`(h+1)/2\le(2h+1)/3`$.

## 5. Intermediate divisors

Set

```math
Z_N(T)=X\Pr_s(0<u\le T,\ d,e\text{ consecutive}\mid n).
```

We show that for every $`\delta>0`$,

```math
\lim_{H\to\infty}\limsup_{N\to\infty}
\Pr(Z_N(T,H)-Z_N(T)>\delta)=0.
\qquad\text{(14)}
```

On (5), any event determined by $`D`$ and the small signs can be imposed together with $`0<u\le T`$ at a cost in the weighted integral of $`X\Pr_s`$ at most $`O_{C,T}(1)`$ times its unweighted small-part probability. Indeed the $`r=1`$ bound (10) is uniform in the small signs and in $`D`$ on the restriction. If an intermediate divisor $`w`$ agrees with either endpoint at all high primes, but $`u\le b_H`$, a modification as in (4) must exist among the small primes. The unweighted probability is bounded by (4), since this finite modification is also allowed in the infinite model. This disposes of such witnesses.

Now let $`0<v=\log(w/d)<u\le T`$. For each high prime the column consisting of the changes from $`d`$ to $`e`$ and from $`d`$ to $`w`$ lies in

```math
\mathcal S=\{(0,0),(0,1),(1,0),(1,1),(-1,0),(-1,-1)\}.
```

Each pattern uniquely specifies the three local exponents. If all first components are zero the normalized contribution is $`O_C(X3^{-k})=o(1)`$ by (6) for the total alone, without counting witnesses. The part $`U>X/2`$ is negligible directly from $`XW\le X^2e^{-X/2}`$ there. Otherwise the high normalized total is at least $`1/2-o(1)`$, and both high signed sums are $`O((T+\log D)/X)=o(1)`$. Thus the affine span of the high patterns contains the origin: otherwise their normalized weighted average would stay a fixed positive distance from it, since there are only finitely many possible spans. A line through zero containing a nonzero pattern is horizontal, vertical or diagonal. The vertical case has first component zero, and horizontal and diagonal mean agreement of $`w`$ at all high primes with $`d`$ and $`e`$, respectively. Only full affine dimension remains.

For full dimension, sum over witnesses, using (6) for the columns augmented by a leading 1. Let the successive pivot indices be $`1<i<j`$ after the initial column at 1 (thus three pivots in total). The number of high patterns for this schedule divided by $`3^k`$ is

```math
\ll 3^{-i}2^{k-j}.
```

Indeed the first $`i-1`$ patterns coincide; between $`i`$ and $`j`$ they are on a fixed line, which contains at most three points of $`\mathcal S`$ (use first coordinates for a nonvertical line). After $`j`$ all six choices are allowed; the pivots have only constantly many choices. There are $`\tau(D)`$ choices for the small part of $`w`$ for each choice of small signs. By (6), the extra normalization $`X`$ and the widths $`T/X`$, the total integral on $`\mathcal B`$ for these witnesses is bounded by the supremum over allowed counts and small parts of

```math
\ll_{C,T}
\sum_{i<j}3^{-i}e^{\ell_i}\,
2^{k-j}\tau(D)e^{\ell_j-t}
+o(1).
\qquad\text{(15)}
```

Here the discrepancy error is negligible even after multiplying by $`X^2 2^k\tau(D)`$ on $`\mathcal B`$, by (2), (12) and (13). The sum over $`i`$ is bounded since $`\ell_i\le(i+C)/a`$. For $`j`$ in shell $`\ell`$,

```math
k-j+\omega(D)\le A(t-\ell)+C',
```

and the number of such $`j`$ is also at most $`A(t-\ell)+C'`$, by (12) at $`Xe^{-\ell}`$. Hence (15) is

```math
\ll_{C,C',T}\sum_{\ell<B}(1+t-\ell)e^{-(1-A\log 2)(t-\ell)}+o(1)=o(1)
```

since $`t-B\ge 3\log t`$. Markov's inequality and removal of the count restrictions prove (14).

## 6. Large gaps

Put

```math
Z_N=X\Pr_s(d<e\text{ consecutive}\mid n).
```

For a consecutive pair with $`u>z>0`$, every prime $`p\mid n`$ with $`\log p\le z`$ must occur to full exponent in $`d`$, since otherwise $`dp`$ would be intermediate. Thus the signs of those primes are forced.

Cover $`T<u\le X`$ by intervals $`(z,ez]`$. Above $`\log Y`$ take $`z=Xe^{-\ell-1}`$ for $`0\le\ell<B`$; below $`\log Y`$ take $`z=e^m`$ with $`m\ge\lfloor\log T\rfloor`$ and $`e^m\le\log Y`$. All lower endpoints are among the thresholds in (12). In a given interval, let $`q_0`$ be the number of forced primes and $`k_f`$ the number of free high labels, namely the initial segment with $`\log p>z`$. They depend only on the counts and $`D`$; in particular

```math
q_0\ge a\log z-C',\qquad q_0+k_f\ge k.
```

The sign probability of the forced values is at most $`3^{-q_0}`$. If all free high signs coincide, including the case of no free labels, the combined probability is at most $`3^{1-q_0-k_f}`$, and (6) for the total bounds this part of the weighted integral of $`X\Pr_s`$ by $`O_C(X3^{-k})`$, summably negligible over the $`O(t)`$ intervals.

Otherwise let $`i`$ be the first free high sign differing from the initial one. The combined sign probability is $`O(3^{-q_0-i})`$. The two pivots at $`1,i`$ allow (6) with $`h=ez/X`$, even after imposing the forced values, which do not depend on the locations within any high shell. Summing over $`i`$ gives a bound for the interval of

```math
O_C\left(z\,3^{-q_0}\sum_{i\ge2} 3^{-i}e^{(i+C)/a}\right)
+O(X^2e^{-c't^{3/2}})
\ll_{C,C'} z^{1-a\log3}+O(X^2e^{-c't^{3/2}}).
```

This holds on $`\mathcal B`$. Since $`a\log3>1`$, summation over both geometric grids and then Markov's inequality give

```math
\lim_{T\to\infty}\limsup_{N\to\infty}\Pr(Z_N-Z_N(T)>\delta)=0
\qquad(\delta>0),
\qquad\text{(16)}
```

after removing the restrictions as before.

## 7. Conclusion

For fixed $`T`$, (3) gives $`L_{T,H}\to\mathbb E_s\min(T,b_\infty)`$ by bounded convergence as $`H\to\infty`$. This tends to $`L(V)`$ as $`T\to\infty`$. Applying (14) and (16) to (8) in that order gives

```math
(R_D,Z_N)\Longrightarrow (R(V), f(\mathbf x)L(V)).
```

Each sign assignment describes exactly one ordered pair of coprime divisors, and conversely. Their total number is $`\prod_{p^h\parallel n}(2h+1)=3^{\omega(n)}R_D`$ when $`n`$ is squarefree above $`Y`$. Consequently $`F(n)X/3^{\omega(n)}=R_D Z_N`$ off the omitted negligible set. Since $`\log n/X\to1`$ in probability, this proves (1). All bounds on exceptional configurations were used on high-mass restrictions; no conclusion about the unrestricted arithmetic mean of $`F`$ is implied.

## Appendix. The continuous process and positivity

Here we give a self-contained proof of the convergence and strict positivity used in §§1–3. Write

```math
 f_h(\mathbf x)=\frac1h\Pr_\sigma\left(0<\sum_i \sigma_i x_i\le h\right)
```

for independent uniform ternary signs. The first three subsections give the moment formula. The last subsection proves positivity without invoking any prior estimate on the minimum divisor gap.

### A.1. The pinned law

Take independent counts $`Z_\ell`$ of law $`\mathrm{Pois}(1)`$ in shells

```math
(e^{-\ell-1},e^{-\ell}],\qquad \ell=0,1,\ldots .
```

Given these counts, sample the points independently with density $`1/x`$ on their respective shells. Order them by increasing shell index, retaining sampling order within a shell. Write $`\ell_i`$ for the shell of point $`i`$. The sum of the points is finite almost surely by expectation. For a fixed typical count sequence $`Z`$, define a finite measure $`Q_Z`$ by integrating all points except the first as above, setting

```math
x_1=1-\sum_{i\ge2}x_i
```

and weighting by $`1/x_1`$ if $`x_1`$ lies in its designated shell, zero otherwise. With $`\gamma`$ Euler's constant, the pinned probability law is

```math
dQ(Z,\mathbf x)=e^\gamma\,d\Pr(Z)\,dQ_Z(\mathbf x).
```

To check normalization, replace $`1`$ by $`v`$ in the construction. The mass $`g_Z(v)`$ is the conditional density of the sum, continuous in $`v`$ because the other points have an atomless total and the first density is bounded for fixed $`Z`$. Its expectation is continuous near $`1`$: on $`v\ge1/2`$, the bound $`e^{\ell_1+1}`$ is needed only when $`\sum_\ell e^{-\ell}Z_\ell\ge1/2`$. Given $`\ell_1=j`$, this last event has probability $`O(e^{-j})`$ by the conditional first moment; also $`\Pr(\ell_1=j)=O(e^{-j})`$. This gives an integrable majorant. For the unconditioned total $`U`$ and $`0<v\le1`$, independence and scaling give $`\Pr(U\le v)=v\Pr(U\le1)`$ by requiring no point above $`v`$. Finally

```math
\mathbb E e^{-\lambda U}=\exp\left(-\int_0^\lambda\frac{1-e^{-u}}u\,du\right)
\sim e^{-\gamma}/\lambda,
```

using the elementary integral for Euler's constant (or integration by parts and $`\Gamma'(1)=-\gamma`$). Thus $`\Pr(U\le1)=e^{-\gamma}`$ and $`\mathbb E g_Z(1)=e^{-\gamma}`$, as claimed.

Set $`a=0.98`$, so $`a\log3>1`$. For fixed integer $`C\ge1`$ use the truncation

```math
\mathcal G_C:\quad a j-C\le K_j:=\sum_{\ell< j}Z_\ell\le 2j+C\qquad(j\ge1).
```

These events increase to full probability both before and after pinning by the strong law and absolute continuity for the count sequence. On $`\mathcal G_C`$ one has $`\ell_i\le(i+C)/a`$ and uniformly summable tails $`\sum_{\ell\ge j}Z_\ell e^{-\ell}\ll_C (j+1)e^{-j}`$. We will use also the same bounds for a finite sequence by imposing the inequalities only up to its last endpoint.

### A.2. Pivot estimates

Fix an integer $`r\ge0`$. For $`r`$ independent assignment rows form columns

```math
w_i=(1,\sigma_{1i},\ldots,\sigma_{ri})^t
```

with independent uniform ternary entries after the first component. Call the first column a pivot and thereafter take the first column outside the span of previous columns until rank $`r+1`$ is reached. For rank $`p\ge1`$ the probability of not increasing rank at the next column is at most $`3^{-(r+1-p)}`$. Indeed the affine slice of the span at first coordinate one has dimension $`p-1`$, and some $`p-1`$ sign coordinates project it injectively to $`\mathbb R^{p-1}`$.

Suppose among the first $`k_0\ge1`$ columns the pivot indices are

```math
i_0=1<i_1<\cdots<i_q,\qquad d_*=r-q.
```

Then this schedule has probability at most

```math
3^{-\sum_{j=1}^q(i_j-1-j)-d_*(k_0-1-q)}. \qquad\text{(A.2)}
```

Each skipped column pays one power of $`1/3`$ for every later pivot plus $`d_*`$ more. If the final slice has strictly fewer than $`3^q`$ ternary points, the probability of the schedule **and** this restriction gains a further factor $`(1-3^{-r})^{k_0-i_q}`$ for $`r\ge1`$: condition at the final pivot and use the improved count on subsequent skips.

For a fixed schedule the matrix of the pivot columns admits a nonsingular square minor using the total row and $`q`$ of the sign rows. Indeed the total row of ones is nonzero, and can be extended to a row basis. The absolute determinant is at least one. If the pivot labels have their continuous shell densities, a prescribed box of widths $`h_0,\ldots,h_q`$ for these linear forms has probability at most

```math
\prod_{j=0}^q e^{\ell_{i_j}+1}\prod_{j=0}^q h_j, \qquad\text{(A.3)}
```

given all other points. This follows by linear change of variables. Under $`Q_Z`$ the analogous full-rank bound for $`r`$ sign intervals has no total width factor: use the fixed total one and the same Jacobian. Explicitly, after eliminating the first point, subtract the first column from the other pivot columns; the determinant on the remaining $`r`$ rows is the same up to sign.

Combining (A.2)–(A.3) on $`\mathcal G_C`$, the cost for a given full-rank schedule, after dividing out the widths, is at most

```math
O_{C,r}(1)\exp\left(-(\log3-1/a)\sum_{j=1}^r i_j\right). \qquad\text{(A.4)}
```

This is summable over all pivot indices. Full rank occurs almost surely for infinite columns, for example because every ternary column pattern occurs infinitely often.

### A.3. Existence of the intensity

Let $`g`$ be a bounded continuous function of finitely many point coordinates. For a typical fixed $`Z\in\mathcal G_C`$, consider

```math
\int g(\mathbf x)\prod_{j=1}^r f_{h_j}(\mathbf x)\,dQ_Z(\mathbf x).
```

As all $`h_j\downarrow0`$ this has a finite limit $`J_r(Z;g)`$ independent of the relative rates. To describe it, average over the assignment matrix, and integrate all nonpivot points with their independent shell laws. Solve for the pivot coordinates so that the total is one and all $`r`$ signed sums are zero. At this solution use the weight

```math
\frac{g(\mathbf x)}{|\det(w_{i_0},\ldots,w_{i_r})|}
\prod_{j=0}^r \frac{1_{\{x_{i_j}\text{ in its shell}\}}}{x_{i_j}}, \qquad\text{(A.5)}
```

understood as zero outside the designated shells. For $`r=0`$ this gives just $`\int g\,dQ_Z`$.

Indeed for positive widths, replace the zero right-hand sides by independent uniform values in $`(0,h_j]`$ in this formula and average. The formula is the preceding change of variables. At the limiting solution no pivot falls on a shell boundary almost surely: conditional on almost every sign matrix, the nonpivot columns still span the entire space, so each solved coordinate varies nontrivially with at least one independent continuously sampled nonpivot. Dominated convergence first for fixed pivots and then by (A.4) proves the assertion, uniformly bounded by a constant depending on $`C,r,\|g\|_\infty`$.

For any positive even $`r`$ expand $`(f_h-f_{h'})^r`$ and apply this result to every term with $`g=1`$, integrating in $`Z`$ restricted to $`\mathcal G_C`$. Their limits cancel. Hence $`f_h`$ is Cauchy in every such $`L^r`$ on this restriction of $`Q`$. The limits are compatible as $`C`$ increases, giving the stated $`f`$ in probability under $`Q`$. In particular $`J_r(Z;g)`$ integrates on $`\mathcal G_C`$ to the corresponding moment of $`f`$ with test $`g`$ (with the factor $`e^\gamma`$ for the pinned law). All moment estimates here are on fixed truncations, not unqualified estimates averaged over all environments.

### A.4. Positivity by retaining a tail

First use the **unpinned** law: all shell labels are independent conditional on the counts. Under this law $`f_h`$ tends in probability to a finite nonnegative random variable $`g`$, again in $`L^2`$ on each $`\mathcal G_C`$. Here are details of the change to the preceding proof. Use $`r=1,2`$ rows of signs, with no total row. Start at rank zero. At rank $`p`$ a new column remains in the span with probability at most $`3^{-(r-p)}`$ by projection onto $`p`$ coordinates. The full-rank pivot schedule $`i_1<\cdots<i_r`$ therefore has probability at most

```math
 3^{-\sum_{j=1}^r(i_j-j)}.
```

After division by the interval widths, integrating the pivots costs at most $`\prod_j e^{\ell_{i_j}+1}`$, since the determinant is a nonzero integer. The product with the schedule bound is summable on $`\mathcal G_C`$ as in (A.4). Nonpivot columns still span the space almost surely, so boundary coincidences have probability zero. The same mixed-width limits prove the asserted convergence.

We have $`\Pr(g>0)>0`$. Require exactly two labels in shell zero and total at most $`1/20`$ in all subsequent shells. This event has positive probability by taking the next finitely many shells empty and applying Markov's inequality to the remaining tail. Its intersection with some $`\mathcal G_C`$ still has positive probability. The intersection does not restrict the locations of the first two labels. Give them signs $`+1,-1`$ and take $`x_2\in[3/5,7/10]`$. For every choice of the remaining signs, the condition for $`f_h`$ now cuts out an interval of length $`h`$ for $`x_1`$ inside shell zero when $`0<h<1/10`$. Thus the first moment of $`f_h`$ on this restriction is bounded below by a positive constant independent of $`h`$. Pass to the limit in $`L^2`$ there.

For $`j\ge1`$ let $`\theta_j\mathbf x`$ discard the first $`j`$ shells and rescale all remaining labels by $`e^j`$. This has the original unpinned law. By taking all first $`K_j`$ signs zero we have

```math
 f_h(\mathbf x)\ \ge\ 3^{-K_j} e^j f_{e^j h}(\theta_j\mathbf x).
```

For each fixed $`j`$, passage in probability gives $`g(\mathbf x)\ge 3^{-K_j}e^jg(\theta_j\mathbf x)`$ almost surely. Hence $`\{g=0\}`$ is contained up to a null set in $`\{g\circ\theta_j=0\}`$, and they have equal probability. The first event is consequently independent of the first $`j`$ shells for every $`j`$, so is independent of itself. Its probability must be zero.

Finally work with $`Q`$. On $`\{K_j\ge1\}`$ the eliminated first label is outside the rescaled tail, and its weight $`1/x_1`$ is at most $`e^j`$. Thus the image of this restricted pinned measure under $`\theta_j`$ is dominated by $`e^{\gamma+j}`$ times the unpinned law, by integrating over the initial shells. For each fixed $`j`$, the displayed inequality still holds, and the right-hand tail expression converges in probability on this restriction to $`3^{-K_j}e^jg(\theta_j\mathbf x)>0`$. The left side converges to $`f`$. Since $`\bigcup_j\{K_j\ge1\}`$ has full pinned measure, we obtain $`f>0`$ almost surely as required.
