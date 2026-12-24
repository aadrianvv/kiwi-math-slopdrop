# The complementary regime of Ford's divisor-counting problem

> **Verification campaign (2026-12):** VERIFIED-AFTER-REPAIR — [report](../../review/reports/r062.md)

Ford [§1.6(iii)](https://arxiv.org/pdf/math/0401223#page=14) asks for the order of the number $`H_r(x,y,z)`$ of integers $`n\le x`$ with exactly $`r`$ divisors in $`(y,z]`$ when $`yz\ge x^{1-c}`$. At $`yz=x`$ he notes the parity obstruction and proves $`H_1(x,x^{1/4},x^{3/4})\asymp x/\log x`$ in (1.8).

Here is a rule for every fixed $`r\ge1`$ throughout

```math
          c_0 yz\le x\le yz,\qquad z\ge y^{1+\delta},
```

where $`0<c_0\le1,\delta>0`$ are fixed and $`y`$ is sufficiently large. Constants can depend on $`r,\delta,c_0`$. Write $`Y=\log y,L=\log z,K=1+\log(L/Y)`$ and

```math
 B_r=\begin{cases}
  1,&r\ \text{odd},\\
  (\log Y)^{1+v_2(r/2)},&r\ \text{even}.
 \end{cases}
```

In the entire fixed-power range $`z\le y^{100(r+2)}`$ the answer is

```math
                          H_r(x,y,z)\asymp\frac{x}{L}B_r.               \qquad\text{(1)}
```

In particular any fixed bounds $`1+\delta\le L/Y\le C`$ give (1), with constants also depending on $`C`$, by the general formula below.

For $`z> y^{100(r+2)}`$, start with $`B_r`$. Use a nonempty unordered list $`e_1,\ldots,e_b\ge1`$ of exponents with $`\sum e_i\le r`$, and positive integers $`D\le T\le r`$. Write

```math
   R=\prod_i(1+e_i),\quad F=TR-D,\quad G=r-2F .
```

Keep only $`0\le G\le D`$. For each retained choice add

```math
    K^{\#\{i:e_i=1\}}
     \prod_{i:e_i\ge2}\frac{y^{1-e_i}}{Y}\ \mathcal M_{T,D,G}(y).       \qquad\text{(2)}
```

To define $`\mathcal M`$, sum over unordered lists of positive integers $`f_1,\ldots,f_s`$ with $`\prod_i(1+f_i)=T`$, allowing the empty list. For each list take the integral

```math
 \int e^{-v}\,dv\ \prod_{i=1}^s e^{-(f_i-1)t_i}\frac{dt_i}{t_i}
```

on the following domain. Require $`0\le v\le 2Y`$, $`1\le t_i\le Y`$. Among the integer vectors $`w`$ with $`0\le w_i\le f_i`$, require exactly $`D`$ with $`w\cdot t\le Y`$ and exactly $`D-G`$ with $`w\cdot t<Y-v`$. If $`\mathcal S`$ denotes the resulting sum including $`B_r`$, then

```math
                       H_r(x,y,z)\asymp \frac{x}{L}\mathcal S .         \qquad\text{(3)}
```

These are bounded-dimensional elementary integrals. In applying the [small-prime simplex rule](supporting/ford/fixed.md) to $`\mathcal M`$, use $`s+1`$ coordinates $`(t_1/Y,\ldots,t_s/Y,u)`$ with $`u=v/Y\in[0,2]`$, and add $`u`$ to the normalized cost. Count only the original $`s`$ coordinates for $`q,n_i`$ in that rule. **Multiply its answer by $`Y`$**, since $`dv=Y\,du`$ and there is no reciprocal denominator for $`u`$. Thus a simplex of minimum cost $`m`$ with minimizing face of dimension $`d`$ contributes, for each ordering there,

```math
             y^{-m}Y^{1+q-(s+1-d)+M}(\log Y)^p
```

up to constants, with $`M,p`$ defined by the linked rule. For instance $`T=D=1,G=0`$ gives $`0\le v<Y`$, of mass $`1-e^{-Y}\asymp1`$, as the rule with this factor predicts.

## A partition and an elementary sieve estimate

It suffices to prove upper bounds with $`x=yz`$ and lower bounds with $`x=c_0 yz`$. Put $`\theta=n/(yz)\le1`$. If $`P>y`$ is a prime factor and $`m=n/P`$, then $`m<z`$. If additionally $`P\nmid m`$, write

```math
 F(m)=\#\{d\mid m:d>y\},\qquad G_\theta(m)=\#\{d\mid m:\theta y\le d\le y\}.
```

The number of interval divisors of $`n`$ is exactly

```math
                          2F(m)+G_\theta(m).                          \qquad\text{(4)}
```

Indeed the divisors with $`P`$ are in bijection by complementation with divisors of $`m`$ at least $`\theta y`$, and those without it are the divisors of $`m`$ exceeding $`y`$.

Write $`D_y(a)=\#\{d\mid a:d\le y\}`$, and $`P^+(a)`$ for the greatest prime factor with $`P^+(1)=1`$. We record a useful sieve bound. If $`2\le w\le M\le V\le X`$, the count of integers up to $`X`$ having at most $`r`$ distinct prime factors in $`(w,M]`$ and none in $`(M,V]`$ is

```math
             \ll_r X\,\frac{\log(2w)}{\log V}(1+\log\log(3M))^r.    \qquad\text{(5)}
```

Indeed their harmonic sum is at most the right side times $`O(1)/X`$ times $`\log X`$, by Mertens' product formula and summing the at most $`r`$ exceptional prime powers. For any divisor-closed set of positive integers up to $`X`$, its cardinality is bounded by a constant times $`X/\log X`$ times its harmonic sum, provided it contains 1. Discard values up to $`\sqrt X`$, weight the others by $`\log n`$, and use
$`\sum_{p^k\le t} k\log p\ll t`$ after removing the full power of each prime in turn. This proves (5).

For any fixed $`j\ge0`$, let $`d_*(m)`$ be the largest divisor of $`m`$ at most $`y`$. Then

```math
        \sum_{m:F(m)=j,\ P^+(m)\le y}\frac{d_*(m)}{my}\ll_j1.                     \qquad\text{(6)}
```

In fact $`d=m/d_*(m)`$ is the $`(j+1)`$st smallest divisor of $`m`$, so $`\Omega(d)\le j`$. Write $`q=d_*(m)\le y`$. If $`m`$ has all primes at most $`y`$, then $`d\le y^j`$. Also $`q`$ has at most $`j`$ distinct prime factors strictly below $`d`$. Thus for $`d\le y^j`$ we may bound the number of $`q`$ by

```math
           \ll_j y\,\frac{(1+\log\log(3d))^j}{\log(2d)}
```

using (5) with $`V=M=\min(y,d/2)`$, treating bounded $`d`$ trivially. Summing with weight $`1/(dy)`$ converges, since the reciprocal sum of integers with $`\Omega(d)\le j`$ and $`\log d\le 2^i`$ is $`O_j((1+i)^j)`$ by Mertens' theorem.

## The common lower bound

For odd $`r`$ choose a fixed integer $`H>\max(2^r,1/c_0)`$. Take $`y/2<m\le y`$ with $`2^{r-1}\parallel m`$ and no odd primes up to $`H`$. There are $`\gg_{r,c_0} y`$ choices by the Chinese remainder theorem and each has exactly $`r`$ divisors up to $`H`$. Choose primes $`P`$ with $`H<z/P<H+1/2`$, taking $`H`$ integral. Then $`P>y`$, $`mP\le c_0yz`$, and the interval divisors are exactly $`P`$ times those $`r`$ divisors. This gives $`\gg x/L`$ distinct examples.

For even $`r=2j`$ choose $`0<\epsilon<\min(1/4,\delta/3)`$. We claim

```math
 \sum_{\substack{m\le y^{1+\epsilon},\ P^+(m)\le y\\F(m)=j}}
                \frac1m\gg_j(\log Y)^{1+v_2(j)}                     \qquad\text{(7)}
```

with constants also depending on $`\epsilon`$. Use Ford's (9.4), with $`d_i(g)`$ the $`i`$th smallest divisor of $`g`$,

```math
 \sum_{\substack{g\le Z\\\tau(g)\ge j+1}}
    \frac{\log(d_{j+1}(g)/d_j(g))}{g}
                 \gg_j (\log Z)(\log\log Z)^{1+v_2(j)}.
```

Take $`Z=y^\epsilon`$. For each $`g`$ choose primes $`p`$ with
$`y d_j(g)/g<p\le y d_{j+1}(g)/g`$. Such $`p`$ lie in $`(g,y]`$, and $`m=pg`$ has the required conditions, by complementing divisors of $`g`$. They are counted without duplication. Mertens' estimate with error $`O(1/Y)`$ yields reciprocal mass at least $`\log(d_{j+1}(g)/d_j(g))/Y-O(1/Y)`$, sufficient after summing as the accumulated error is $`O(1)`$. This proves (7). By (6), restricting to $`d_*(m)<c_0 y/2`$ costs $`O_{r,c_0}(1)`$. For these $`m`$, choose primes $`P`$ with $`c_0/2< mP/(yz)\le c_0`$. Then $`P>y`$ and (4) gives $`r`$ exactly. The prime number theorem now yields the lower bound $`(x/L)B_r`$.

## Upper bound in the fixed-power range

Assume $`1+\delta\le L/Y\le C`$ for a fixed $`C`$. Discard $`n\le yz/Y^2`$. Set $`\alpha=\min(\delta/8,1/8)`$, $`V=y^\alpha`$. Call a divisor $`d`$ of $`n`$ a boundary divisor if $`\theta y\le d\le y`$. We show that integers counted by $`H_r`$ with any boundary divisor contribute $`O(yz/Y)`$.

Write $`n=da`$ and split $`d`$ into $`y/(2t)<d\le y/t`$ for dyadic $`1\le t\le Y^2`$. Thus $`a\le z`$. At most $`r`$ distinct primes $`p\mid a`$ can lie in $`(2t,V]`$, since each supplies $`dp\in(y,z]`$. If none occur, (5) with zero exceptional primes and $`w=M=2t`$ bounds the contribution by

```math
                   \ll (y/t)\, z\,\log(4t)/Y.
```

Otherwise let $`p`$ be the largest such prime. Then $`d`$ has at most $`r`$ prime factors below $`p/(2t)`$, counting distinct primes, since each such prime $`q`$ yields $`dp/q\in(y,z]`$. Group by

```math
        2^i\le 1+\log(p/(2t))<2^{i+1},\qquad i\ge0 .
```

By (5) with $`M=V`$ there replaced by $`\exp(2^i-1)/2`$ and $`w=2`$, the count of $`d`$ is
$`\ll_r(y/t)(1+i)^r 2^{-i}`$, using the trivial bound for small $`i`$. For $`a`$ apply (5) with $`w=2t`$, $`M=\min(V,2t\exp(2^{i+1}))`$. This gives

```math
             \ll_{r,\delta} (z/Y)\log(4t)\,(1+i+\log(4t))^r .
```

The product of these bounds sums to $`O(yz/Y)`$ over $`i`$ and dyadic $`t`$.

Without a boundary divisor, all interval divisors pair up by complementation: their complements are at most $`z`$ and at least $`\theta y`$, so must exceed $`y`$. Discard squares, costing $`O(\sqrt{yz})`$. This proves the odd case. For even $`r=2j`$, the interval $`(y,\sqrt n]`$ now contains exactly $`j`$ divisors. To replace $`\sqrt n`$ by $`\sqrt{yz}`$, discard all remaining integers with a divisor in $`(\sqrt n,\sqrt{yz}]`$. Both this divisor and its complement lie in

```math
          [\sqrt{yz}/Y^2,\sqrt{yz}]\subset(y,z/V].
```

Each factor has at most $`r`$ distinct prime factors below $`V`$, since multiplying the other factor by each gives an interval divisor. For each dyadic interval $`(D,2D]`$ of possible divisors there are at most

```math
       \ll \frac{D(1+\log Y)^r}{Y}\cdot
                 \frac{yz(1+\log Y)^r}{D Y}
```

pairs by (5), and only $`O(1+\log Y)`$ intervals. Thus this too costs $`O(yz/Y)`$. Apply Ford's Theorems 4 or 5 to $`H_j(yz,y,\sqrt{yz})`$, where $`y\sqrt{yz}\le(yz)^{1-c}`$ for some fixed $`c=c(\delta)>0`$. This gives (1).

## Upper bound for very large $`z`$

Now $`z> y^{100(r+2)}`$. Discard $`n\le yz/L^2`$, and integers divisible by any prime power $`p^i>z`$ with $`i\ge2`$. The latter cost $`O(yz\,z^{-1/4})`$ by summing $`yz\,z^{-1/4}p^{-3i/4}`$. No prime above $`z`$ can occur, since the complementary factor would be $`<y`$ and there would be no interval divisors. The part composed of primes at most $`y`$ is at most $`y^{r+1}`$, since otherwise the first partial product of successive primes exceeding $`y`$ and the next $`r`$ products are all in $`(y,y^{r+2}]`$. At most $`r`$ prime factors above $`y`$ occur with multiplicity, since each prime power among them gives an interval divisor. Thus some prime $`P>z^{1/(2r)}`$ occurs. We can assume it occurs only once, since repetitions of such large primes cost $`O(yz\,z^{-1/(2r)})`$ by summing reciprocals of squares. Put $`m=n/P`$ and apply (4).

If $`m`$ is $`y`$-smooth and $`G_\theta(m)\ge1`$, then $`\theta\le d_*(m)/y`$. For fixed $`m`$ the count of $`P`$ is
$`\ll_r yz\, d_*(m)/(m y L)`$ by the prime number theorem, since the upper endpoint is at least $`z^{1/(2r)}`$ whenever any choice exists. Thus (6) gives $`O(yz/L)`$. If $`G_\theta(m)=0`$ then $`r=2j`$ and $`F(m)=j`$. For these smooth $`m`$ we have

```math
                  \sum_m \frac1m\ll_r (\log Y)^{1+v_2(j)}.
```

Indeed $`m\le y^{r+1}`$, and for $`Z=y^{10(r+2)}`$ multiply each such $`m`$ by a prime in $`(Z^3/(2m),Z^3/m]`$. All such primes exceed $`Z`$, so the distinct products contribute to $`H_j(Z^3,y,Z)`$. The prime number theorem and Ford's Theorems 4 or 5 give the bound. Counting $`P`$ by $`O_r(yz/(mL))`$ now gives the contribution $`O_r((yz/L)B_r)`$.

Otherwise write $`m=a\prod_i q_i^{e_i}`$ with $`a`$ smooth and $`q_i`$ distinct primes above $`y`$. Then $`T=\tau(a)`$, $`D=D_y(a)`$, $`F(m)=TR-D\ge T`$. In particular $`T\le r`$ and we have one of the retained patterns in (2). Write $`a=\prod_i p_i^{f_i}`$ with distinct primes $`p_i\le y`$. The logarithms $`t_i=\log p_i`$ and $`v=-\log\theta`$ satisfy exactly the vector-count tests defining $`\mathcal M`$, although we allow $`t_i<1`$ and $`v>2Y`$ in this discrete description. The reciprocal sum for each $`q_i`$ with $`e_i=1`$ is $`O(K)`$, and for $`e_i\ge2`$ it is $`O_r(y^{1-e_i}/Y)`$ by the prime number theorem and dyadic summation.

Here are details comparing the remaining variables to the integral. Partition the nonnegative $`(t,v)`$ orthant into unit cubes of integer lower corners $`(l,h)`$. On a cube set

```math
               M(l,h)=e^{-h}\prod_i\frac{e^{-(f_i-1)l_i}}{1+l_i}.
```

The integral over its intersection with the stated domain is $`O_r(M(l,h))`$. The count of prime choices $`p_i,P`$ for fixed $`q_i`$ is

```math
            \ll_r \frac{yz}{L\prod_i q_i^{e_i}} M(l,h)
```

by the prime number theorem on each coordinate and by $`P\le yz e^{-h}/m`$, $`P>z^{1/(2r)}`$. We may ignore cubes with $`h>2Y`$ by charging their geometric sum to the cube with the same $`l`$ and $`h=\lfloor 3Y/2\rfloor`$. This cube still meets the vector tests, which are independent of $`v`$ for $`v>Y`$. The same replacement may be made for any admissible point slightly above $`2Y`$ in a boundary cube.

For each exact pattern of included vectors at the two cutoffs, every admissible point with $`t_i>0`$ and $`0\le v\le 2Y`$ lies in a cell having a strict interior point after division by $`Y`$. To see this, reduce $`v`$ to $`3Y/2`$ if it exceeds that value, then decrease all $`t_i`$ slightly and increase $`v`$ slightly more than the maximum decrease of any dot product. This makes both weak inclusions and weak exclusions strict, preserving every strict test. Choose one fixed interior point $`w`$ in normalized coordinates per nonempty pattern. Given any occupied cube choose an admissible point $`b`$ in it and move to

```math
                       (1-C/Y)b+Cw
```

for a sufficiently large fixed $`C=C(r,c_0)`$. Every constraint then has enough slack to contain the entire new unit cube, with all coordinates above any prescribed fixed threshold, in particular $`v>\log(1/c_0)`$. The movement is bounded, so the weights $`M`$ are comparable and only boundedly many original cubes map to each new cube. The integral on the new cube is $`\gg M(l,h)`$. This proves the upper comparison in (2).

## Attaining the mixed terms

Conversely apply the same cube map to cubes carrying the integral. For $`e_i=1`$ take primes $`q_i`$ in $`(2y,z^{1/(10r)}]`$ and for $`e_i\ge2`$ take primes in $`(y,2y]`$, all distinct. These ranges give the same order of reciprocal weights as the upper bounds by Mertens' estimate and the prime number theorem, even requiring distinctness by excluding the bounded list of previously chosen primes. In the new cubes choose distinct primes $`p_i`$ in their respective logarithmic intervals. Taking the fixed threshold large makes their reciprocal-power mass comparable to the indicated factors of $`M(l,h)`$ even with distinctness. We have

```math
                 m\le y^r z^{1/10}
```

since $`\Omega(a)\le T-1`$ and all $`q_i\le z^{1/(10r)}`$. For each choice take $`P`$ in the interval prescribed by the new $`v`$ coordinate. The smallest possible endpoint is at least $`yz e^{-2Y}/m>z^{1/2}`$, so $`P`$ is the unique largest prime and the prime number theorem gives the matching lower count on every cube. Also $`P\le yz/m<z`$ since $`m>y`$. The construction gives $`n\le c_0yz`$ and (4) supplies exactly $`r`$. Different tuples can only repeat an integer by bounded label permutations, and the cube map has bounded multiplicity. This proves the lower comparison and completes (3).

Finally when $`L/Y`$ stays bounded, a mixed term with $`G=0`$ has $`F=r/2`$, and at least one of $`T,D`$ is not divisible by $`2^{1+v_2(F)}`$. The mass estimate in [supporting/ford/mass.md](supporting/ford/mass.md) and the trivial bound from the number of singleton primes give $`O((\log Y)^{v_2(F)})`$. If $`G\ge1`$ then some vector satisfies $`Y-v\le w\cdot t\le Y`$. When $`v\le Y/2`$, one coordinate with positive coefficient is $`\gg_r Y`$ and ranges over an interval of length $`O_r(v)`$ given the others. Its integral costs $`O_r(v/Y)`$ and the rest cost $`O_r((1+\log Y)^r)`$. The $`v>Y/2`$ tail is exponentially small. Thus every such term is $`O(1)`$. This verifies the assertion following (1).

## Prior work and what is new

[Ford's discussion after Theorem 5 and (1.8)](https://arxiv.org/pdf/math/0401223#page=10) identifies the complementary-divisor obstruction and gives the order for one case with a single divisor. [De la Bretèche](https://doi.org/10.1090/crmp/046/02) already uses smooth reciprocal masses for a long interval with much larger $`x`$; the [historical notes](supporting/ford/complement-prior.md) give the hypotheses reported in the review of that chapter. The order estimate here covers all fixed exact multiplicities for $`x\asymp yz`$ and $`z\ge y^{1+\delta}`$, including the second cutoff in the mixed terms and the [extension to $`x>yz`$](supporting/ford/above.md). This addresses a subrange of Ford's §1.6(iii), not the full problem. No finite computation is required.
