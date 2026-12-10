> **ID:** `Wave 47.2` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2011
> **Target / Source:** [MathOverflow 79646](https://mathoverflow.net/q/79646)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Prior open-math-agents Lean proof gives coarse bounds; retained scope is the exact threshold and maximizing chain.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The exact worst boundary-box ratio for order polytopes

**Sharp answer to [Guy Adini, MathOverflow 79646](https://mathoverflow.net/questions/79646/an-isoperimetric-inequality-for-order-polytopes?r=31) (2011).** Fix a dimension $`d\ge1`$ and the anchored mesh of side $`1/k`$, $`k\ge1`$. Count closed grid boxes meeting the boundary of an order polytope in the numerator, and boxes wholly contained in it in the denominator (a box may count in both). When $`k\ge d`$, the unique worst poset is a total order. For closed boxes indexed inside the unit cube its exact ratio is

```math
\frac{[z^d](1-z)^{k-2}(1-2z)^{1-k}-\binom{k-d-1}{d}}{\binom{k}{d}},
```

with a binomial coefficient set to zero when its top argument is less than $`d`$. When allowing the exterior closed boxes of the ambient tiling as well, replace $`k`$ by $`k+2`$ in the first coefficient expression only. In either closed-box convention the least $`k`$ guaranteeing ratio at most 1 for every $`d`$-element poset is asymptotic to $`d^2/\ln\mu`$, where $`\mu>1`$ is the root of $`\mu^3-\mu-1=0`$. No finite uniform ratio can be guaranteed for $`k<d`$.

## Why the chain maximizes the ratio

For a poset $`P`$ let $`e(P)`$ be its number of linear extensions. Its order polytope is the union of the $`e(P)`$ coordinate-permuted chain simplices: sort coordinates, breaking ties by a linear extension of the tied induced subposet. If a box meets the boundary of $`O(P)`$, choose a point of intersection and a chain simplex containing it. The point belongs to the boundary of that simplex because its interior lies in the interior of $`O(P)`$. Thus $`B(P)\le e(P)B(C_d)`$.

Every closed box wholly contained in a chain simplex has its $`d`$ one-dimensional cell indices in strictly increasing order along that chain. A box with distinct indices has at most one such total ordering, so these $`e(P)\binom{k}{d}`$ boxes are all distinct and lie in $`O(P)`$. Thus $`I(P)\ge e(P)I(C_d)>0`$ for $`k\ge d`$. Combining proves the extremal inequality. If $`P`$ is not a chain, two incomparable elements can be consecutive in a linear extension: start with an extension of the union of their strict predecessor ideals, then take the two consecutively and finish. Give these two elements the same cell index, and the other elements indices increasing in that extension. This box lies in $`O(P)`$ (comparable elements still have strictly ordered indices) but does not belong wholly to any chain simplex. Hence $`I(P)>e(P)I(C_d)`$ and the ratio is strictly smaller. For $`k<d`$ the chain has zero denominator and positive numerator.

## Exact chain enumeration with closed boxes

Scale the unit cube to $`[0,k]^d`$, and label the coordinate intervals $`[a-1,a]`$ by $`a=1,\ldots,k`$. A box with labels $`a_1,\ldots,a_d`$ meets the chain simplex if and only if $`a_i-a_j\le1`$ for every $`i<j`$. Necessity comes from the lower endpoint at $`i`$ and upper endpoint at $`j`$; for sufficiency choose the running maximum of the lower endpoints. Containment is equivalent to strictly increasing labels and has count $`\binom{k}{d}`$. A box lies entirely in the interior exactly when $`2\le a_1`$, $`a_d\le k-1`$, and consecutive label gaps are at least two. Subtract the staircase offsets $`0,1,\dots,d-1`$ to count these boxes by $`\binom{k-d-1}{d}`$. Since the closed box is connected, every box that touches the simplex without touching its boundary must lie entirely in its interior.

Let $`T_d(k)`$ count the boxes meeting the simplex. Split a valid label sequence into blocks starting with each new strict record high. For a record value $`j\ge2`$, subsequent positions in its block have two choices $`j-1,j`$; a block of record 1 instead consists only of ones. The selected record values occur in strictly increasing order and their blocks are independent. In the variable $`z`$ marking dimension (sequence length), we get

```math
\sum_{d\ge0}T_d(k)z^d
=\left(1+\frac{z}{1-z}\right)
\left(1+\frac{z}{1-2z}\right)^{k-1}
=\frac{(1-z)^{k-2}}{(1-2z)^{k-1}}.
```

If using ambient closed boxes, the only additional nonempty possibilities for a coordinate index are $`0`$ and $`k+1`$, and the running-maximum criterion remains unchanged after clipping to $`[0,k]`$. Hence the replacement by $`T_d(k+2)`$.

## The quadratic mesh threshold

Suppose $`d\to\infty`$ and $`d^2/k\to\lambda<\infty`$. Ignoring record 1 gives a lower bound for $`T_d(k)`$; allowing record 1 to have the same two choices as all other records gives an upper bound. These are respectively

```math
\sum_{j=0}^{d-1}\binom{k-b}{d-j}\binom{d-1}{j}2^j,
\qquad b=1,\ 0.
```

Divide by $`\binom kd`$. For fixed $`j`$ both terms converge to $`(2\lambda)^j/j!`$. For domination, $`\binom{k-b}{d-j}/\binom kd\le(d/(k-d+1))^j`$ for $`b=0,1`$, and $`\binom{d-1}j\le d^j/j!`$; hence the sum tends to $`e^{2\lambda}`$. Changing $`k`$ to $`k+2`$ in the numerator has the same limit, as $`\binom{k+2}d/\binom kd\to1`$. The strict-interior quotient $`\binom{k-d-1}d/\binom kd\to e^{-\lambda}`$ follows by taking logarithms of the product of its $`d`$ factors. The maximal ratio thus tends to $`e^{2\lambda}-e^{-\lambda}`$.

If $`k\ge d`$ but $`k/d^2\to0`$, even the weakly increasing label sequences give $`T_d(k)/\binom kd\ge \binom{k+d-1}d/\binom kd`$; the logarithm of the right side is at least $`d(d-1)/k`$ by comparing paired factors $`(k+i)/(k-i)`$. Thus the ratio diverges in that regime. The limiting function at finite $`\lambda`$ increases strictly and crosses 1 at $`\lambda=\ln\mu`$. The convergence and small-mesh-parameter exclusion prove the least sufficient $`k`$ is $`(1+o(1))d^2/\ln\mu`$.

## Half-open convention

If the cells partition $`[0,k]^d`$ disjointly by right-open intervals, including $`k`$ only in the final interval, the same chain argument proves extremality. Contact now requires weakly increasing labels (a reversed pair on adjacent labels cannot meet at the excluded right endpoint), and being entirely in the interior requires distinct increasing labels from $`\{2,\ldots,k-1\}`$. The exact extremal ratio is therefore

```math
\frac{\binom{k+d-1}{d}-\binom{k-2}{d}}{\binom kd}.
```

It tends to $`e^\lambda-1`$ on the same scale, giving the threshold $`d^2/\ln2`$ instead. For half-open boxes on the whole ambient grid the corresponding two upper arguments are $`k+d`$ and $`k-1`$, with the same asymptotic threshold. The distinction matters because aligned closed cells can share a boundary point.

## Prior and scope

The chain-simplex triangulation is standard [Stanley order-polytope theory](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf). The [public Left to Solve result](https://lefttosolve.com/p/mo-79646), PR 206305, posts coarse separate upper/lower bounds for the same closed-grid question, not the exact extremum or threshold; that prior result is not claimed. The exact ratio, strict chain extremality, and limiting constants are the contribution. No matching earlier exact answer found in internal or indexed literature and public proof/Lean searches. The mesh is anchored and axis aligned, as in the submitted public setup; independently shifted meshes are not asserted.
