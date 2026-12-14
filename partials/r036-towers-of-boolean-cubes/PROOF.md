# Full-chain maximizers from towers of two-, three- and four-dimensional cubes

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r036.md)

## Prior work and what is new

Johnson, Leader and Russell, [Set Systems Containing Many Maximal Chains](https://arxiv.org/abs/1309.4643), singled out $`t=3`$ and $`t=n/2`$ after Conjecture 5. We prove the $`t=3`$ case for every multiple of three and the mixed $`2,3`$ case of their Conjecture 6. The [four-cube argument](four.md) proves $`t=4`$ and the mixed $`3,4`$ case. We determine the maximum count for every feasible family size through $`1+7n/3`$, but not every equality case at the intervening sizes. The general conjectures have counterexamples, including for $`t=n/2`$ (see [the source notes](PRIOR.md)).

The original paper already gives the first range $`n\le|\mathcal A|-1\le3n/2`$ and the compression lemma used in the four-cube argument. The two estimates for mixed towers include their equality cases. The [intervening sizes](add.md) and [boundary cases](boundary.md) also address the poset problem; the two maxima need not agree, as explained in the latter.

## The two- and three-cube bound

Write $`c(\mathcal A)`$ for the number of chains of length $`n+1`$ in a family $`\mathcal A\subseteq 2^{[n]}`$, and put $`y=(9/2)^{1/5}`$. We prove the inequality

```math
 c(\mathcal A)\ \le\ 2^{n/2} y^{|\mathcal A|-1-3n/2}.                 \qquad\text{(1)}
```

In particular, for all nonnegative integers $`a,b`$ with $`n=2a+3b`$ and $`|\mathcal A|=1+3a+7b`$, the maximum is exactly $`2^a6^b`$. Indeed the bound gives this value since $`2^{3/2} y^{5/2}=6`$. Take an ordered partition of the ground set into $`a`$ pairs and $`b`$ triples. Include the whole Boolean interval between each pair of successive partial unions, starting at the empty union. This family has the given size and its full chains correspond to ordering each block independently.

In fact every equality case of (1) is such a tower.

## Costs of transitions between ranks

Assume a full chain exists and discard every set on no full chain. Discarding decreases the right side strictly if anything is discarded. Let $`m_i`$ denote the number of remaining sets on rank $`i`$, so $`m_0=m_n=1`$. Let $`M_i`$ be the zero-one matrix of inclusion between ranks $`i`$ and $`i+1`$, with the lower rank indexing rows. Their ordered product is the scalar chain count. Give a transition between ranks of sizes $`p,q`$ the bound

```math
              w(p,q)=\sqrt{2 y^{p+q-3}}.
```

The product of all these bounds is precisely the right side of (1) for the remaining family. We will apply submultiplicativity of the Euclidean operator norm, sometimes grouping adjacent matrices before bounding.

**Internal transitions.** If $`p,q\ge2`$, then $`\|M_i\|<w(p,q)`$. Distinct rows have at most one common 1, and the same holds for columns. Thus every row of $`M_iM_i^\top`$ sums to at most $`q+p-1`$, giving $`\|M_i\|^2\le p+q-1`$. For $`s=p+q\ge7`$ this is strictly less than $`2y^{s-3}`$, since $`y>4/3`$, $`2(4/3)^4>6`$ and successive left sides grow by a factor at most $`7/6`$.

For the other cases transpose to make $`p\le q`$. If $`p=2`$, $`q\in\{2,3,4\}`$, then the Gram matrix has off-diagonal at most one and diagonal sum at most $`q+1`$. Its largest eigenvalue is bounded by

```math
  \frac{q+1+\sqrt{(q-1)^2+4}}2
           < 2(4/3)^{q-1}.
```

Indeed, the diagonal entries lie between $`1`$ and $`q`$ because every retained set is on a full chain, and the inequality follows by substitution. For $`p=q=3`$, if all row and column sums are at most two then the squared norm is at most four. Otherwise transpose and reorder so the first row is full. The other rows have at most one 1 each. The Gram matrix then sends $`(2,1,1)^\top`$ to a vector coordinatewise at most four times itself, so its spectral radius is at most four (conjugate by the diagonal matrix with these three entries and use row sums). Again $`4<2y^3`$.

**At a singleton rank.** A transition of sizes $`1,2`$ or $`2,1`$ has norm $`\sqrt2=w(1,2)`$. For three consecutive sizes $`1,p,q`$ with $`p\ge3`$ and $`q\ge2`$, the product of the two matrices has norm at most $`2\sqrt q`$. Indeed from a fixed set to a given set two ranks higher there are at most two paths. This gives

```math
  \|M_i M_{i+1}\|^2 \le 4q
      < 4 y^{q+1}\le w(1,p)^2 w(p,q)^2,
```

where $`y^{q+1}>q`$ follows for $`q=2,3`$ from $`y>4/3`$ and then by induction since $`(q+1)/q\le4/3`$ for $`q\ge3`$. The reversed statement follows by transposition.

## Joining the estimates

Split at every singleton rank. Within a segment of length at least four transitions, apply the singleton estimate from either end, using one transition if the neighboring rank has size two and two transitions otherwise. These uses are disjoint and every remaining transition is internal. The resulting product bound is strict, since either a two-transition estimate was used or at least one internal transition remains.

In shorter segments every set lies in the Boolean interval between the singleton endpoints. In length one the count is $`1<w(1,1)`$ since $`y<2`$. In length two the middle rank necessarily has size two, giving equality. In length three the interior sizes $`p,q`$ belong to $`\{2,3\}`$ and the count equals the number of inclusion edges between them. The product bound is $`6y^{p+q-6}`$. For $`(2,2)`$ there are at most three edges, fewer than $`6/y^2`$ since $`y^2<2`$. For $`(2,3)`$ or $`(3,2)`$ there are at most four edges, fewer than $`6/y`$ since $`y<3/2`$. For $`(3,3)`$ the entire interval is present, giving equality.

This proves (1), and equality requires that every segment be a full two- or three-dimensional cube. The successive endpoint differences give exactly the asserted ordered partition.

## Further results and checks

The [intervening sizes](add.md) and [boundary cases](boundary.md) give the full range $`n\le |\mathcal A|-1\le 7n/3`$ for both the set and poset problems. The [four-cube argument](four.md) proves the next sharp inequality, with equality at mixed towers of three- and four-cubes. It leaves some intermediate sizes above this range open. See the [literature notes](PRIOR.md) for the status of the unrestricted questions.

Run the following from the repository root using Python 3.10 or later with assertions enabled. The first two calculations are part of the corresponding proofs. The last independently tests set families through dimension nine and posets through seven.
```sh
python3 partials/r036-towers-of-boolean-cubes/boundary.py
python3 partials/r036-towers-of-boolean-cubes/four.py
python3 partials/r036-towers-of-boolean-cubes/check.py
```

**Replay, 14 December 2026.** Python 3.12.16 with assertions enabled: the boundary calculation printed all 17 listed words (0.08 s); the four-cube calculation checked 18,794 internal and 47 end pairs, with one possible tight end (12.87 s); the independent small cases all passed (1.19 s). The scripts use the standard library only. Timings are illustrative.
