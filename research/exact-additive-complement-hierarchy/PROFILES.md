# Growth profiles of exact additive complements

*Research draft. Fixed finite arity. Answers the growth questions in Kiss and Sándor's preprint, Problems 3 and 4, by classifying all admissible asymptotic counting profiles.*

Write $`\mathbb N_0=\{0,1,\ldots\}`$ and $`A(x)=|A\cap[0,x]|`$. An exact tuple of order $`h`$ consists of infinite sets $`A_1,\ldots,A_h\subseteq\mathbb N_0`$ with

```math
 A_1+\cdots+A_h=\mathbb N_0,\qquad \prod_{j=1}^h A_j(x)\sim x .
```

Here exactness refers to the asymptotic counting product, **not** unique representation of every integer.

## Theorem

Fix $`h=r+1\ge2`$. Up to permutation and coordinatewise asymptotic equivalence, the counting profiles of exact tuples of order $`h`$ are precisely

```math
 \left(f_1(x),\ldots,f_r(x),\frac{x}{F(x)}\right),\qquad
 F(x)=\prod_{j=1}^r f_j(x),                                             \tag{1}
```

where the $`f_j`$ are arbitrary positive, nondecreasing, unbounded, slowly varying functions on $`[1,\infty)`$. Here slowly varying means $`f_j(cx)/f_j(x)\to1`$ for every fixed $`c>0`$; for monotone functions it suffices to check $`c=2`$.

Thus for $`h\ge3`$ we may take all $`r`$ thin factors to have asymptotically the **same** growth, for example $`(\log(2+x))^2`$. No permutation then has each next count equal to a subpower of its predecessor. For $`h=2`$, even $`f_1(x)=\exp(\sqrt{\log(2+x)})`$ is possible, far beyond $`O(\log x)`$ while still $`x^{o(1)}`$.

## Necessity

This direction follows from the classical two-factor theorem of Narkiewicz. If $`U,V`$ are infinite additive complements with $`U(x)V(x)\sim x`$, one of the two counting functions is slowly varying; the other is then asymptotic to $`x`$ divided by that slowly varying count. In particular, their growth exponents are 0 and 1 in some order. Indeed any nondecreasing slowly varying function $`f`$ satisfies $`f(x)=x^{o(1)}`$ by iterating $`f(2x)\le 2^\varepsilon f(x)`$ from a sufficiently large scale, for arbitrary $`\varepsilon>0`$.

The positive-integer version applies on $`\mathbb N_0`$ as well: translate each set by 1, changing each counting function by at most 1 and leaving eventual coverage intact.

Apply this to each $`A_j`$ and the sumset $`V_j`$ of all remaining factors. Nonnegativity gives

```math
 \lfloor x\rfloor+1\le A_j(x)V_j(x)\le\prod_i A_i(x)\sim x.
```

Therefore every $`A_j`$ has growth exponent either 0 or 1, and exactly one has exponent 1 by the product condition. All the others are slowly varying and the remaining asymptotic follows. This refines only the description of the profiles, not the known one-large-factor assertion.

## Sufficiency

### 1. Coding each new point once

Assign to coordinate $`j`$ its own two distinct primes $`p_j,q_j`$, all $`2r`$ primes different. For every dyadic integer $`Y=2^v`$ with $`v\ge0`$, put $`m_j(Y)=\lfloor f_j(Y)\rfloor`$. For each prime $`\ell\in\{p_j,q_j\}`$, let $`P_\ell(Y)`$ be the least nonnegative power of $`\ell`$ which is at least $`\max(1,m_j(Y)^2)`$. Write

```math
 D_j(Y)=P_{p_j}(Y)P_{q_j}(Y),\qquad D(Y)=\prod_j D_j(Y).
```

Both $`D(Y)`$ and $`\max_j m_j(Y)`$ are $`Y^{o(1)}`$. Choose a fixed initial dyadic scale such that from then on $`D(Y)(1+\max_j m_j(Y))\le Y`$.

When $`m_j(Y/2)< k\le m_j(Y)`$ at such a scale $`Y`$, place a point $`a_{j,k}`$ in $`[Y,2Y)`$, subject to

```math
 a_{j,k}\equiv k\pmod{D_j(Y)},\qquad
 a_{j,k}\equiv0\pmod{D_i(Y)}\quad(i\ne j).                              \tag{2}
```

Choose points increasing in $`k`$ for each $`j`$. This is possible by the Chinese remainder theorem: each next point costs at most $`D(Y)`$ available consecutive integers. The finitely many labels preceding the start are unused. Call $`Y`$ the birth scale of $`a_{j,k}`$. Add 0 to each $`A_j=\{a_{j,k}\}\cup\{0\}`$. Then $`A_j(x)\sim f_j(x)`$: for $`Y\le x<2Y`$ its count lies between $`m_j(Y/2)+O(1)`$ and $`m_j(Y)+O(1)`$.

### 2. Recovering nearly optimal moduli at every large scale

Fix dyadic $`X\to\infty`$. Choose dyadic $`Y_X=o(X)`$ tending to infinity with $`m_j(Y_X)\sim f_j(X)`$ for every $`j`$. This follows by diagonalization: for each fixed $`t`$, all $`f_j(X/2^t)/f_j(X)\to1`$; let $`t=t(X)\to\infty`$ sufficiently slowly with $`t(X)\le\frac12\log_2 X`$ and take $`Y_X=X/2^{t(X)}`$.

For each $`j`$ use only indices

```math
 L_j:=\lceil\sqrt{m_j(X)}\rceil\ \le k\le m_j(Y_X).
```

Their number $`W_j=m_j(Y_X)-L_j+1`$ satisfies $`W_j\sim f_j(X)`$, so these ranges are nonempty for all sufficiently large $`X`$. No inverse-function regularity is used: the dyadic count is allowed to remain constant for arbitrarily long stretches, and at a jump we insert every skipped label in the same scale interval. Their birth scales are between $`U_j`$, the first dyadic $`Y`$ with $`m_j(Y)\ge L_j`$, and $`Y_X`$. In particular, they are beyond the fixed initial scale for all sufficiently large $`X`$.

Choose $`M_j=p_j^u q_j^v\le W_j`$ with $`M_j\sim W_j`$, and retain precisely the first $`M_j`$ of these consecutive labels. To see why this is possible, $`\log q_j/\log p_j`$ is irrational by unique factorization. For every fixed $`\varepsilon>0`$ finitely many of its nonnegative multiples modulo 1 have all circular gaps less than $`\varepsilon`$, by density of irrational rotations. For all sufficiently large $`W`$ we can thus pick bounded $`v`$ with the fractional part of $`\log_{p_j}W-v\log_{p_j}q_j`$ below $`\varepsilon`$, then take $`u`$ to be the nonnegative integer part. This yields a number in $`[Wp_j^{-\varepsilon},W]`$. Taking the largest permissible one gives the claim.

**Triangularity.** Order the coordinates by increasing $`U_j`$, breaking ties arbitrarily. If $`U_i\le U_j`$, any retained $`a_{j,k}`$ has birth scale $`Y\ge U_i`$, so

```math
 m_i(Y)^2\ge L_i^2\ge m_i(X)\ge M_i.
```

Thus $`M_i\mid D_i(Y)`$, since each prime power in $`M_i`$ is at most $`M_i`$. By (2), retained points in coordinate $`i`$ run through every residue modulo $`M_i`$, and retained points in **later** coordinates vanish modulo $`M_i`$. Earlier points may have arbitrary residues there. To realize any prescribed residue of a sum modulo $`M=\prod M_i`$, choose the points in that order, correcting one congruence at a time; later choices cannot undo previous ones. This proves full coverage modulo $`M\sim F(X)`$, by sums of size less than $`T_X=2rY_X=o(X)`$. The birth-time ordering is what permits completely unrelated growth rates.

### 3. The last summand

For each sufficiently large dyadic $`X`$, include in $`B`$ all multiples of this $`M=M(X)`$ in $`[X-T_X,2X)`$. Every integer in $`[X,2X)`$ has a representation: first select the thin summands to match the residue, then subtract their sum. Add a finite initial interval to $`B`$ to cover all remaining integers using the zero summands.

For completeness we verify the count at arbitrary $`x`$. The contribution from a full dyadic block is at most $`(X+T_X)/M(X)+1`$. Uniformly for $`X\le x<2X`$, the contribution from that block up to $`x`$ is at most $`(x-X+T_X)/M(X)+1`$. If the next dyadic block contributes early, it costs at most $`T_{2X}/M(2X)+1=o(x/F(x))`$, and all larger ones contribute nothing eventually.

For fixed $`J`$, the last $`J`$ preceding blocks and the current partial one cost together at most $`(1+o(1))x/F(x)`$ by slow variation and the estimates above. For the older blocks use $`F(2Z)/F(Z)\le\sqrt 2`$ for all sufficiently large dyadic $`Z`$. With $`Z=X2^{-j}`$ this bounds $`Z/F(Z)`$ by $`2^{-j/2}X/F(X)`$ whenever $`Z`$ exceeds that fixed threshold. Hence the remaining tail is $`O(2^{-J/2}x/F(x))+O(1)`$ with an absolute implied geometric factor after increasing the threshold. Let $`J\to\infty`$. This proves $`B(x)\le(1+o(1))x/F(x)`$. Representation gives the reverse asymptotic bound, completing (1).

## Comparisons and scope

- S. Z. Kiss and C. Sándor, [*On a problem of Chen and Fang related to infinite additive complements*](https://doi.org/10.4064/aa201217-2-3), Acta Arith. 200 (2021), 213–220. See [author manuscript, pp. 2–4](https://real.mtak.hu/129809/1/k%C3%A9zirat1.pdf#page=3), Theorem 1.4, Corollary 1.7 and Problems 1.9–1.10, or [arXiv version](https://arxiv.org/pdf/2012.09675#page=4), Problems 3–4. Existence of some exact tuple in every arity and the one-large-factor conclusion are prior. The new claim is simultaneous prescription of all slowly varying thin profiles, not a new proof of bare existence.
- The necessary two-factor dichotomy is used in its standard corrected formulation; see e.g. [Ruzsa, *Exact additive complements*](https://arxiv.org/pdf/1510.00812#page=1), equations (1.3)–(1.4), and [Chen–Fang](https://impan.pl/shop/en/publication/transaction/download/product/116615#page=2), equation (1.2). The accessible Kiss–Sándor manuscript appears to have a denominator typo in its restatement. The arXiv text immediately after Problem 3 says “Problem 2” at the two-factor endpoint; the corresponding author manuscript instead points to Problem 1.9, the growth question. We use the displayed questions themselves.
- This theorem constructs sets with the given *asymptotic counts*. It does not say that every fixed set with those counts admits an exact complement; that would be a different question.


- For the modular construction, [Ruzsa's 1996 proof for geometric sequences, p. 56](https://real-j.mtak.hu/5475/1/StudScientMath_32.pdf#page=58) already uses a two-prime multiplicative density fact and local residue coverage extended to blocks. [Ruzsa 2017, §4](https://arxiv.org/pdf/1510.00812#page=5) discusses the residue-block method more generally. The new step here is to prescribe all thin profiles at once, using coordinate birth times to order the congruences, rather than assuming one shared progression of scales.
