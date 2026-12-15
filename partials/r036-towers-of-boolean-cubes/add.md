# The intervening family sizes

The proof of [the tower inequality](PROOF.md) also gives the exact maximum count in Johnson–Leader–Russell Question 1 for a contiguous range of family sizes. Let $`s=|\mathcal A|-1`$ and suppose

```math
      3n\le 2s,\qquad 3s\le 7n-5.
```

Write $`2s-3n=5b+r`$ with $`0\le r\le4`$, and put $`a=(n-3b-r-2)/2`$. Then

```math
                  \max c(\mathcal A)=2^a6^b F_{r+3},                 \qquad\text{(2)}
```

where $`F_1=F_2=1`$ are the initial Fibonacci numbers. The same formula holds whenever $`2s\ge3n`$, $`3s\le7n`$ and $`r=0`$ or $`3`$, allowing negative $`a`$ in the expression.

To see attainability in the displayed range, $`a`$ is an integer and $`5a=7n-3s-r-5\ge0`$ by divisibility and $`r<5`$. Use $`a`$ two-cubes and $`b`$ three-cubes together with one segment of length $`L=r+2`$ on fresh coordinates. On each intermediate rank $`i`$ of that segment select just $`[i]`$ and $`[i-1]\cup\{i+1\}`$ (using local coordinates). It contributes $`2L-1`$ to $`s`$ and has $`F_{L+1}`$ chains, since each internal matrix is
$`\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)`$. This gives the stated parameters and count. When $`a<0`$ in the additional cases, $`a=-1`$. For $`r=0`$ omit the length-two segment and use $`b`$ three-cubes. For $`r=3`$ replace the length-five segment and the formal negative two-cube by a three-cube with a single singleton deleted. Its contribution to $`s`$ is six and it has four chains.

## Loss factors

Continue with the notation and transition bounds of the tower proof. Divide counts or norms by the product of their allotted bounds to get their **ratios**. For a single segment of length $`L`$ and cost $`S`$ (number of its sets minus one), its denominator is $`2^{L/2}y^{S-3L/2}`$, so denominators multiply exactly. We claim its ratio is at most

```math
 R_j=\frac{F_{j+3}}{2^{(j+2)/2} y^{j/2}},\qquad
                  j\equiv 2S-3L\pmod 5,\quad 0\le j\le4.
```

Here $`R_0=1`$, and the other four values are between $`0.890`$ and $`0.926`$ by substitution. For lengths at most three the claim follows from the cases in the tower proof. In particular the $`2,3`$ inner sizes have ratio at most $`R_3`$ and the $`2,2`$ inner sizes at most $`R_1`$.

For $`L\ge4`$ group the first two and last two transitions as pairs. In either direction, a pair with sizes $`1,p,q`$ has squared ratio at most

```math
             \frac{\min(4q,\,q+3\binom p2)}{4y^{2p+q-5}}.          \qquad\text{(3)}
```

Indeed at most $`\binom p2`$ of the $`q`$ final sets can receive two paths, by taking the union of two distinct intermediate sets (intersection in the reversed direction). The ratio is at most $`0.962`$ for $`(p,q)=(2,2)`$, at most $`0.950`$ for $`(3,3)`$, and at most $`0.907`$ otherwise. To verify the last assertion, for $`p\ge4`$ use the numerator $`4q`$ and maximize $`q/y^q`$ at $`q=3`$. For $`p=2`$ use $`q+3`$, decreasing after division by $`y^q`$ for $`q\ge2`$. For $`p=3`$ check $`q=2,3,4`$ and use $`(q+9)/y^q`$ decreasing from $`q=4`$. These numerical inequalities follow already from $`1.3509<y<1.3510`$.

Any single internal transition with at least one size above two has ratio at most $`0.968`$. This follows from the internal bounds in the tower proof for size sums at most six. For sum $`u\ge7`$ use $`(u-1)/(2y^{u-3})`$ for the squared ratio, decreasing from $`u=7`$.

Consequently any end pair outside $`(2,2),(3,3)`$ yields total ratio at most $`0.907\cdot0.962<0.890`$. An end pair $`(3,3)`$ when $`L\ge5`$ forces an adjacent internal transition touching size three, so the ratio is at most $`0.950\cdot0.968\cdot0.962<0.890`$. When $`L=4`$ and both end pairs are $`(3,3)`$, their middle rank is shared and (3) gives a product at most $`3/y^4=R_3`$, as required since $`S=10`$. If both end pairs are $`(2,2)`$ and some internal rank exceeds two, at least two transitions in between touch that rank, giving at most $`(0.962\cdot0.968)^2<0.890`$.

It remains to consider segments with all intermediate sizes two. Each internal matrix has at most three ones. Starting at $`(1,1)`$, a transition from a vector with sorted entries $`x\ge z\ge0`$ gives sorted entries at most $`(x+z,x)`$ coordinatewise. Thus at most $`F_{L+1}`$ paths result. Here $`S=2L-1`$ so $`j\equiv L-2`$; the resulting ratio equals $`R_j`$ for $`2\le L\le6`$. For $`L\ge7`$ it decreases from $`21/(2^{7/2}y^{5/2})=7/8`$, since successive Fibonacci ratios from $`F_6/F_5`$ onward lie in $`[8/5,13/8]`$ by the recurrence and $`13/8<\sqrt{2y}`$.

Finally, two or more segments of nonzero residue give a ratio at most $`0.926^2<0.890`$, and with at most one such segment the ratio is bounded by $`R_r`$. Each discarded set in the tower proof introduces a further factor $`1/y<0.890`$, so the bound holds even if discarding changes the residue. Multiplying $`R_r`$ by the full denominator gives (2).

## Posets

In the displayed range the same number (2) is the maximum number of linear extensions of an $`n`$-element poset with at most $`1+s`$ antichains, answering Question 8 there. Its order ideals form a family of the prescribed maximum size or smaller, since an ideal is determined by the antichain of its maximal elements and every antichain arises. Its full chains are precisely the linear extensions. If necessary pad this family to size $`1+s`$ to apply the upper bound. Conversely the attaining family above is itself the ideal family of a poset. Take the ordinal sum of the blocks, using antichains for the cubes and the order $`i\prec j`$ iff $`i+2\le j`$ on the last block. An ideal of size $`i`$ inside that block contains all elements through two below its greatest element, so it has exactly the two stated possibilities on intermediate ranks.
