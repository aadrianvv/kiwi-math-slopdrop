# Sharp one-sided moments for interval counts and consecutive gaps

This supplement to the [spacing proof](PROOF.md) uses its notation and estimates. For a sequence of distinct points on the circle of circumference one, define

```math
 E_n(x)=\#\{j\le n:x_j\in[x,x+r/n)\}-r,
 \qquad Z_n(i)=n\,\ell_{n,i}^{(r)}-r,
```

where $`\ell_{n,i}^{(r)}`$ is the clockwise length from the $`i`$th point in circular order to the point $`r`$ places on, counting a full turn for $`r=n`$. Let $`N\ge r`$ be any integer. Choose $`n`$ uniformly among the integers $`N\le n<2N`$ and then choose $`x`$ uniformly on the circle or $`i`$ uniformly from the $`n`$ points, respectively.

**Theorem.** For all sufficiently large $`r`$, each $`\sigma\in\{-1,1\}`$ and all $`1\le p\le\infty`$, each of the two norms

```math
 \|(\sigma E)_+\|_p,\qquad \|(\sigma Z)_+\|_p
```

is at least an absolute constant times

```math
 H_p(r)=\min\{\sqrt{p\log r},\log r\}.
```

For the binary van der Corput sequence both are at most an absolute constant times $`H_p(r)`$, even for each fixed $`n\ge r`$. Constants are uniform in $`p`$. In particular the logarithmic lower bound occurs already at moments of order $`\log r`$.

[Korsky, §§5–7](https://arxiv.org/abs/2609.07196v2) uses averaged count discrepancy estimates and Halász's planar theorem to bound the one-sided extrema. [Clément and Steinerberger, Theorems 2–3](https://arxiv.org/abs/2511.14637) give uniform logarithmic upper bounds for the example. Here the interval length is prescribed for every prefix, and the moment assertion includes sampling the starting point of a span from the point set itself. The argument does not assert a global improvement for classical star discrepancy.

## Averaging the smoothing argument

Use the main proof with $`q=r`$, writing $`b(t)=r/t`$ for its moving length on the circle of circumference $`N`$. Put $`n=\lfloor Nt\rfloor`$ and let $`t`$ range over $`[1,2]`$. Normalizing Lebesgue measure here gives the stated distribution of $`n`$. Define

```math
 A=\int_1^2\|D(t,\cdot)\|_1\,dt,
 \qquad D(t,x)=F(t,x+b(t))-F(t,x).
```

For any one of the four norms $`B`$ in the theorem,

```math
 A\ll B+r/N. \qquad\text{(6)}
```

Indeed, the count increment from length $`b(t)`$ to $`Nr/n`$ is nonnegative with spatial mean $`r-nb(t)/N\le r/N`$. This gives the claim for counts by the zero mean of $`E_n`$.

For spans write $`Y_i`$ for the sorted points on the scaled circle, extended by $`Y_{i+n}=Y_i+N`$, and put $`\delta_i=Y_{i+r}-Y_i-b(t)`$. Almost everywhere the count minus $`r`$ equals

```math
 \sum_{i\in\mathbb Z}\left(\mathbf1_{Y_{i+r}-b(t)\le x}-\mathbf1_{Y_i\le x}\right).
 \qquad\text{(7)}
```

Only finitely many differences are nonzero at each $`x`$. This follows by subtracting the last index at $`x`$ from the last index at $`x+b(t)`$ and then subtracting $`r`$. Each summand is a signed interval of length $`|\delta_i|`$. Since

```math
 \delta_i=(N/n)Z_n(i)+Nr/n-b(t),\qquad 0\le Nr/n-b(t)\le r/N,
```

integrating absolute values over one period gives (6) by the empirical zero mean of $`Z_n`$.

For a lower bound assume $`B\le\log r`$. The main proof's estimate (2) now holds in integrated form,

```math
 \int_{3/2}^2\|\partial_x P_L F_t\|_1\,dt\ll (1+A)/\sqrt L .
```

Indeed set $`u=\theta b(t)`$, $`0\le\theta\le1`$, in that proof. The comparison time is $`s=t/(1+\theta/J)\in[1,2]`$ for $`3/2\le t\le2`$ and $`J\ge2`$ and its change of variables costs at most two in the time integral. Thus the terms $`J\|D(t,\cdot)\|_1`$ and $`J\|D(s,\cdot)\|_1`$ cost $`O(JA)`$ together. The time variation term remains $`O(L/J)`$. Average in $`\theta`$ as before. This integrated estimate is all that (5) uses.

## Testing the moving count

For arbitrary $`N`$ let $`\rho=N/2^{\lfloor\log_2 N\rfloor}\in[1,2)`$. Use the spatial widths $`w_i=\rho 2^i`$ in $`[r^{1/16},W]`$, $`W=r^{1/8}`$, and time lengths $`h_i=2^{-i}/8`$. Their number $`m`$ is comparable to $`\log r`$. Use the time interval $`[3/2,2)`$ for the Haar functions, with normalized pairing $`2\,dt\,dx/N`$ there. These rectangles tile because $`N/w_i`$ is a power of two. At most $`N/2`$ insertion times lie in the interior. Thus at least $`1-\rho/8\ge3/4`$ of the area is empty, and the analogue of (4) has singleton lower bound $`3\rho/(4\cdot128)`$ and product upper bound $`\rho\,2^{\min S-\max S}/128`$, by the same area computation. The replacement cost is still at most $`W/N`$. Estimate (5) holds with $`B+2`$ replaced by $`O(1+A)`$ since $`1/h_i\le8W`$.

For $`1\le p<2`$ test with $`\mathrm{Im}\prod_i(1+\mathrm i f_i/\sqrt m)`$. Its absolute value is at most $`e^{1/2}`$. The stationary singleton contribution to the pairing with $`D`$ is at least $`3\sqrt m/(4\cdot128)`$, while the nonsingleton stationary terms total $`O(1)`$ by the geometric series of the main proof. All moving and replacement errors cost $`o(1)`$ since $`(1+1/\sqrt m)^m=r^{o(1)}`$. Thus $`A\gg\sqrt m`$, and (6) suffices for all four norms.

Now take $`2\le p\le\infty`$, write $`s=p/(p-1)`$ with $`s=1`$ at infinity, and take

```math
 \epsilon=\tfrac1{32}\min\{1,\sqrt{p/m}\},\qquad
 R=\prod_i(1+\sigma\epsilon f_i).
```

As in the main proof, since the nonsingleton cost is at most $`\rho m\epsilon^2/(128(1-\epsilon))`$ and the remaining errors total $`o(1)`$,

```math
 \sigma\langle D,R\rangle\gg m\epsilon\asymp H_p(r). \qquad\text{(8)}
```

Moreover $`\|R\|_s\ll1`$ on $`[3/2,2]`$ times the scaled circle with measure $`2\,dt\,dx/N`$. Indeed, Taylor's formula (for $`1\le s\le2`$ and $`|u|\le 1/32`$ the second derivative of $`(1+u)^s`$ is at most $`3(s-1)`$) yields

```math
 R^s\le\prod_i(1+C(s-1)\epsilon^2+s\sigma\epsilon f_i)
 \qquad\text{(9)}
```

for $`C=2`$, and each factor is positive. All nonconstant products of the $`f_i`$ integrate to zero. The constant term is bounded since $`m(s-1)\epsilon^2=O(1)`$.

## Testing at moving endpoints

The test still has bounded conjugate moment at the moving points, despite possible clustering. Uniformly in every fixed scaled position $`y`$,

```math
 \int_{3/2}^2 R(t,y-b(t))^s\,dt\ll1. \qquad\text{(10)}
```

Indeed, for each nonempty product $`f_S`$ the corresponding integral is $`O(W^2/r)`$ in absolute value. On each of at most $`16W`$ constant time pieces the spatial function has periodic primitive bounded by $`W`$. Apply integration by parts as in (5), now against the constant function $`1`$. Summing the expanded nonconstant terms of (9) costs at most

```math
 O(W^2/r)\,(1+C(s-1)\epsilon^2+s\epsilon)^m=o(1).
```

This proves (10).

We may even replace $`R`$ in (10) by its supremum over spatial shifts of size at most $`d=r^{1/32}`$. Indeed each spatial discontinuity lies on the grid of mesh $`w_{\min}/2`$, where $`w_{\min}`$ is the smallest retained width. The moving point has speed between $`r/4`$ and $`r`$, so the set of times within $`d`$ of this grid has measure $`O(d/w_{\min}+d/r)`$. Its contribution is $`o(1)`$ since

```math
 (1+\epsilon)^{ms}\le(33/32)^{2m}\ll r^{\log_2(33/32)/4}=o(r^{1/32}).
```

Averaging this enlarged version of (10) over all $`2N`$ point positions controls the empirical $`s`$-moment at the moving endpoints $`Y_{i+r}-b(t)`$, since $`n\ge N`$ on $`[3/2,2]`$ and $`i\mapsto i+r`$ is a cyclic permutation.

## Transfer to the exact counts and spans

To change from $`D`$ to the exact count error $`E_n(x/N)`$ on $`[3/2,2]`$, the mean changes by at most $`2r/N`$ and the added count is a sum of indicators of intervals ending at $`Y_j-b(t)`$ of length at most $`r/N\le 1`$. Their total pairing with $`R`$ is $`O(r/N)`$ by the enlarged (10), summing over at most $`2N`$ fixed point positions with measure $`dx/N`$. Thus the correction is $`O(1)`$, negligible in (8). Since $`R`$ is nonnegative, Hölder's inequality and (9) give the bound for $`\|(\sigma E)_+\|_p`$. Restriction from $`[1,2]`$ to $`[3/2,2]`$ costs only an absolute factor in all these norm bounds.

By (7), the positive test against $`\sigma D`$ costs at most $`O(r/N)`$ from the change of mean, plus the time integral of

```math
 \frac1N\sum_{i=1}^n(-\sigma\delta_i)_+
 \sup_{|u|\le |\delta_i|} R(t,Y_{i+r}-b(t)+u).
```

To prove the assertion for spans choose $`B=\|(-\sigma Z)_+\|_p`$. The terms with $`|\delta_i|\le d`$ cost $`O(B+r/N)`$ by empirical Hölder and the enlarged (10). The others cost at most

```math
 O\big((1+\epsilon)^m d^{-1}(B+r/N)^2\big)=o(1),
```

by $`p\ge2`$ and $`B\le\log r`$, using $`v\mathbf1_{v>d}\le v^2/d`$ for $`v=(-\sigma\delta_i)_+`$. Apply (8) to finish.

## Matching upper bound

Take the van der Corput sequence starting at index zero. Decompose a prefix of length $`n`$ into aligned blocks in decreasing order of its occupied binary digits. A block of length $`2^k`$ is a translated grid of mesh $`2^{-k}`$ by reversal of binary digits. Write $`\lambda=r/n`$. All the blocks with $`2^k\le1/\lambda`$ together form a subset of a single translated grid of mesh at least $`\lambda/2`$. Their indices form the final remainder in a block aligned at a multiple of $`2^{1+\lfloor\log_2(1/\lambda)\rfloor}`$. Their total count and expected count on an interval of length $`\lambda`$ are bounded absolutely.

There are at most $`1+\log_2 r`$ finer blocks. Each contributes a centered interval indicator $`g_k(2^k x\bmod1)`$ to $`E_n(x)`$. For a uniform $`x`$, condition their sum on the decreasing sigma fields generated by $`2^j x\bmod1`$, $`j\ge0`$. Every term with $`k\ge j`$ stays unchanged. For $`k<j`$ averaging on the $`2^{j-k}`$ preimages gives a conditional expectation of absolute value at most $`2^{k-j}`$. Thus the reverse martingale differences have absolute bounds with sum of squares $`O(1+\log r)`$. They vanish before the first fine scale, are bounded by an absolute constant through the last, and decay geometrically thereafter. The full range from the first fine scale through the last has length at most $`1+\log_2 r`$, even if some digits are absent. The final conditional expectations tend uniformly to zero. Azuma–Hoeffding on finite reversed segments and integration of the tail give the bound $`O(\sqrt{p\log r})`$ for finite $`p`$, and the block count gives $`O(\log r)`$.

Finally the prefix contains a full grid of mesh at most $`2/n`$ and lies in one of mesh at least $`1/(2n)`$. Thus $`|Z_n(i)|\le 2(|E_n(x_i)|+1)`$ when $`x_i`$ here denotes the sorted starting point, by moving at most $`|E_n(x_i)|+1`$ gaps to the desired endpoint. Throughout the disjoint arcs of length $`1/(4n)`$ starting at these points, $`E_n`$ changes by at most two, by the minimum gap. Integrating on these arcs bounds the empirical span norms by an absolute constant times $`1+\|E_n\|_p`$. This proves both upper bounds.
