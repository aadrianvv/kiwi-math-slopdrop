# Computing first-order Mahler irrationality exponents above two

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r173.md)

Supplement to the [first-order Mahler proof](../../results/number-theory-and-additive/r091-first-order-mahler-numbers/PROOF.md).

**Claim.** Given the equation and enough initial Laurent coefficients to specify a nonrational solution $`f`$, the common exponent $`\mu`$ of its irrational integer specializations is computable to any prescribed accuracy. There is also a procedure which outputs $`\mu`$ **exactly as a rational number** and halts whenever $`\mu>2`$. Its termination on this domain does not require prior knowledge of a lower bound above two. We do not give a decision procedure for $`\mu=2`$.

Here the input is $`d\ge2`$, $`A,B,C\in\mathbb Q[z]`$, $`AB\ne0`$, and a finite initial Laurent segment as in §1 for the promised nonrational $`f\in\mathbb Q((z^{-1}))`$ satisfying $`B(z)f(z)=A(z)f(z^d)+C(z)`$. We consider integer $`b`$ with $`|b|\ge2`$ strictly inside the convergence domain and $`f(b)`$ irrational, as in the main proof. No test of the input promise or run-time estimate is claimed.

## Prior work and what is new

[Badziahin, Theorem 2 and discussion](https://arxiv.org/pdf/1806.02946#page=2) gives the homogeneous degree-ratio formula and discusses exact computation in many cases above two. For the affine equation [Rajchert, end of Chapter 4](https://arxiv.org/pdf/2411.10733#page=35) already bounds the relevant primitive gap starts once one large gap is known. [Chapter 5, opening](https://arxiv.org/pdf/2411.10733#page=37) specifies the remaining need: to determine the cancellation degrees throughout each candidate sequence. [The conclusion](https://arxiv.org/pdf/2411.10733#page=61) also explains how to approximate the exponent by bounding what later gaps could contribute.

The additional result here is a terminating test for the cancellation tail on **every** large-gap chain in this first-order class. Thus the exact procedure halts whenever $`\mu>2`$; the approximation procedure, unlike the exact one, has an accuracy cutoff that works also at $`\mu=2`$.

We use the notation and results of the main proof. The issue is that existence of a periodic tail for $`G_n`$ need not by itself tell us how to certify its beginning. At infinite orbits, a coefficient could in principle vanish once very late. A standard Mahler auxiliary-polynomial argument rules out indefinite uncertainty.

## 1. Analytic input at an expanding place

Let $`|\cdot|_v`$ be any ordinary complex or $`p`$-adic absolute value, extended to the algebraic closure, and use its completion. At this place $`f`$ converges for sufficiently large $`|z|_v`$. Indeed choose a large positive integer $`N`$ with $`r-s-(d-1)N<0`$ and truncate $`f`$ to the terms with exponent above $`-N`$, calling the truncation $`P`$. The bounded-degree series $`g=z^N(f-P)`$ satisfies

```math
 g(z)=\alpha(z)g(z^d)+\beta(z),\quad
 \alpha(z)=z^{-(d-1)N}a(z),\quad
 \beta(z)=z^N(TP-P).
```

Here $`\deg\alpha<0`$ and $`\deg\beta\le0`$ by the formal identity. In $`w=1/z`$, both coefficients are convergent power series near zero, and $`\alpha`$ has zero constant term. Repeated substitution determines every coefficient of $`g`$. Convergence follows, for example, by choosing a real radius $`0<\eta<1`$ so small that the sum of absolute coefficients of $`\alpha`$ weighted by $`\eta^i`$ is below $`1/2`$ and the corresponding sum for $`\beta`$ is finite. The substituted terms then have summable weighted norms. Thus it suffices to supply $`P`$, including its highest exponent and all coefficients above $`-N`$. Since $`\alpha`$ has zero constant term, the coefficient recursion now determines each further coefficient after finitely many rational operations. The Laurent continued fraction can be computed to any fixed number of convergents: each search for a leading nonzero remainder terminates by nonrationality.

The series $`f`$ is transcendental over $`\mathbb Q(z)`$. Here is an elementary verification. Otherwise let its monic minimal polynomial be $`F(z,X)`$ of degree $`e>1`$ in $`X`$. The monic polynomial

```math
 a(z)^e F\left(z^d,\frac{X-c(z)}{a(z)}\right)
```

also has root $`f`$ and degree $`e`$, so equals $`F`$. Comparing the coefficients of $`X^{e-1}`$ shows that the negative of that coefficient divided by $`e`$, say $`q(z)`$, satisfies $`Tq=q`$. Put $`h=f-q`$. Then $`h=a(z)h(z^d)`$ and the nonzero rational function $`J(z)=F(z,q(z))`$ satisfies $`J(z)=a(z)^e J(z^d)`$. Thus $`h^e/J`$ is unchanged by $`z\mapsto z^d`$ and hence constant by its Laurent expansion. At every nonzero finite point the order of $`J`$ is divisible by $`e`$, because a failure would propagate to all $`d^n`$th roots of that point. The order at infinity is also divisible by $`e`$ by the identity for $`h^e/J`$, hence so is the order at zero. Factoring $`J`$ into monic irreducibles over $`\mathbb Q`$ shows it is a scalar times an $`e`$th power in $`\mathbb Q(z)`$. Then $`h`$ divided by that rational $`e`$th root has constant $`e`$th power, so is constant in $`\mathbb Q((z^{-1}))`$, a contradiction.

We need the following local consequence of Mahler's method. For an algebraic $`y`$ with $`|y|_v`$ sufficiently large, $`f(y)`$ is transcendental. Take $`|y|_v>1`$ large enough for convergence and to avoid all zeros and poles of $`a`$ and poles of $`c`$ along $`y_k=y^{d^k}`$. Suppose $`f(y)`$ were algebraic. Then all $`f(y_k)`$ belong to a fixed number field $`K`$ containing $`y`$ and $`f(y)`$, by the functional equation. For the absolute logarithmic Weil height $`\mathrm h`$,

```math
 \mathrm h(y_k)=d^k\mathrm h(y),\qquad
 \mathrm h(f(y_k))\le C d^k
```

for a fixed $`C`$. Indeed $`f(y_{k+1})=(f(y_k)-c(y_k))/a(y_k)`$, so the height grows by at most $`O(d^k)`$ at step $`k`$, using the sum and product inequalities for heights and evaluation of the fixed rational coefficients.

For each sufficiently large positive integer $`m`$ choose $`0\ne E\in\mathbb Z[X,Y]`$ of degree at most $`m`$ in each variable such that $`E(1/z,f(z))`$ vanishes at infinity to order at least $`\lfloor m^2/2\rfloor`$. This is possible for large $`m`$ because cancelling the initial negative powers of $`1/z`$ adds at most $`m\max(0,\deg f)`$ conditions to the $`\lfloor m^2/2\rfloor`$ required, fewer in total than $`(m+1)^2`$. The resulting Laurent series is nonzero by transcendence. Thus for fixed $`m`$ and sufficiently large $`k`$,

```math
 0<|E(1/y_k,f(y_k))|_v\le C_m |y|_v^{-d^k\lfloor m^2/2\rfloor}.
```

On the other hand, the evaluated element has height at most $`m(\mathrm h(y)+C)d^k+O_E(1)`$, by bounding the polynomial at each place by the product of the two maximum norms to power $`m`$ times a coefficient bound. For a nonzero element $`w`$ of $`K`$ we have $`-\log|w|_v\le[K:\mathbb Q]\mathrm h(w)`$ by the product formula. Dividing by $`d^k`$ and passing to the limit would give

```math
 \lfloor m^2/2\rfloor\log|y|_v\le [K:\mathbb Q]m(\mathrm h(y)+C),
```

impossible for large $`m`$. This proves the local claim.

## 2. Certifying the tail at an infinite orbit

Fix $`x`$ from Section 2.1 of the main proof, and choose a place with $`|x|_v>1`$. This can be done by testing conjugates at infinity and primes dividing the leading coefficient of the primitive integral minimal polynomial. Put

```math
 D(z)=a(z)\Delta_0(z^d)/\Delta_0(z).
```

Since $`\deg D<0`$, a bound $`W>1`$ beyond which $`|D(z)|_v<1/3`$ can be computed by dominance of leading terms in numerator and denominator. Enlarge $`W`$ to exclude all zeros and poles of $`a,\Delta_0`$ and poles of $`R_0,c`$. Find $`n_0`$ with $`|x^{d^{n_0}}|_v>W`$. The order $`m=\mathrm{ord}_x\Delta_{n_0}`$ is then the common order for all $`n\ge n_0`$.

Let $`s_n`$ be the coefficient at $`(z-x)^m`$ of $`R_n`$ and $`t_n`$ that of $`\Delta_n`$. Proceed by exact rational-function iteration until

```math
 |s_n|_v>2|t_n|_v,\qquad n\ge n_0.
```

This certifies that $`s_i\ne0`$ for every $`i\ge n`$ by the geometric tail bound. All coefficients at smaller exponents have already stabilized. The test uses only algebraic numbers, with decidable comparisons at the chosen place (real algebraic comparisons of squared moduli at infinity, and prime-ideal valuations at finite places).

To see termination, take a fixed $`j\ge n_0`$ large enough that $`y=x^{d^j}`$ is in the range of Section 1. For all $`k\ge0`$, $`R_k`$ is regular at $`y`$, and $`R_k(y)\to f(y)`$. Indeed $`f-R_k=b_k(z)(f-R_0)(z^{d^k})`$ in the notation of the main proof, and the logarithm of its absolute value at $`y`$ is

```math
 \left(\frac{r-s}{d-1}-u-v\right)d^k\log|y|_v+O(k+1)\longrightarrow-\infty
```

for the initial large gap $`[u,v]`$. Here the subscript $`v`$ on the absolute value denotes the place. Since $`\Delta_0(y)`$ is finite and nonzero, (3) gives $`m=\mathrm{ord}_x b_j`$. In $`R_{j+k}=b_j(z)R_k(z^{d^j})+c_j(z)`$ the coefficient $`s_{j+k}`$ therefore equals a **nonzero algebraic multiple** of $`R_k(y)`$ plus a fixed algebraic number. It tends to a nonzero limit by the local claim, whereas $`t_n\to0`$. This proves termination.

## 3. Other orbits and the final algorithm

For zero and roots of unity the proof in Sections 2.2–2.3 is effective. In the strictly increasing order cases, wait until the orders of the increments are nonnegative. In the strictly decreasing cases, wait until they are below the initial order and zero, so the last increment determines each new pole. In constant-order cases, the only possible outstanding test after the indicated splitting into residue classes is the vanishing of a coefficient of the form

```math
 S+T\sum_{i=0}^{k-1}\lambda^i,\qquad T\ne0.
```

For $`\lambda=1`$ the test is linear. For $`\lambda`$ not a root of unity it reduces to $`\lambda^k=Z`$ with algebraic $`Z`$, decidable by taking a place with $`|\lambda|>1`$ as before, and testing up to a bound where the modulus exceeds $`|Z|`$. Testing whether an algebraic number is a root of unity and finding its order are effective by the degree bound on cyclotomic polynomials. These steps yield the preperiod and period in (2) for the finitely many roots of $`AB`$. For the pole orders in that formula carry out the local analysis at both $`x`$ and $`x^d`$ for each such root $`x`$, whether or not $`x^d`$ is itself a root.

The coefficient tests need no oracle for a value of $`f`$; transcendence above was used only to prove termination of the exact search. We can now evaluate the limiting ratio of any large-gap chain exactly by summing the eventually periodic series of Section 3 of the main proof. Set $`K_0=H/(d-1)`$. Every large gap produces a limiting ratio strictly above one, since $`\ell_n-K_0\ge d^n(\ell_0-K_0)`$ and $`U_n/d^n`$ has a positive finite limit. Conversely $`L>1`$ implies a large gap exists.

Enumerate convergents until a large gap occurs and compute its limiting ratio $`1+\delta`$, with $`\delta>0`$. By the bound in Section 3 of the main proof we need only consider starting gaps of length in $`(K_0,M]`$ with left endpoint

```math
 U_0\le K_0+(M+K_0)/\delta.
```

Compute those finitely many chain limits and take their maximum together with $`1+\delta`$. Adding one gives the exact exponent. For approximation to a prescribed rational error $`\epsilon>0`$ one may instead use the same cutoff with $`\delta=\epsilon`$ immediately, and maximize together with $`1`$. All omitted chains have limiting ratio at most $`1+\epsilon`$, with the same uniform bound on their finite terms. This proves both computation claims.
