# The three boundary cases

Use the notation of [the tower inequality](PROOF.md) and [the intervening sizes](add.md). This completes the determination of the maximum number of full chains at every feasible family size up to $`1+7n/3`$. For valid family sizes $`1+s`$ the missing cases have

```math
                      D=7n-3s\in\{1,2,4\}.
```

The exact answers are as follows.

| $`D`$ | Dimension | Maximum |
|---|---|---|
| 1 | $`4+3k`$ | $`8\cdot6^k`$ |
| 2 | $`5+3k`$ | $`14\cdot6^k`$ |
| 4 | $`1+3k`$ | $`6^k`$ |

Here $`k\ge0`$. The would-be cases $`D=1,n=1`$ and $`D=2,n=2`$ exceed the size of the Boolean lattice.

For attainment, take $`k`$ whole three-cubes together with one special segment, joined in a tower as before. In the first two rows take the empty and full sets of the special segment and the following intermediate ranks, writing $`12`$ for $`\{1,2\}`$ and so forth.

* Dimension four uses $`1,2`$ then $`12,13,14`$ then $`123,124,134`$. The last three sets receive $`3,3,2`$ paths.
* Dimension five uses $`1,2`$ then $`12,13`$ then $`123,124,125`$ then $`1234,1235,1245`$. The last three sets receive $`5,5,4`$ paths.

The last row uses a one-cube.

## Reducing to one segment

Recall $`y=(9/2)^{1/5}`$ and put $`B(L,S)=2^{L/2}y^{S-3L/2}`$ for a segment of length $`L`$ containing $`1+S`$ sets. Write $`d=7L-3S`$; this number is additive over segments and $`d\equiv 2S-3L\pmod5`$. Define

```math
 T_1=8/B(4,9),\quad T_2=14/B(5,11),\quad
 T_3=4/B(3,6),\quad T_4=1/B(1,1).
```

They lie respectively in $`(.811,.812),(.863,.864),(.900,.901),(.821,.822)`$. Adding a three-cube preserves $`d`$ and multiplies $`B`$ by six. Thus our target is the ratio $`T_D`$ of the count to $`B(n,s)`$.

We can assume there is a full chain and every set lies on one. Otherwise the tower bound after discarding any unused set gives ratio at most $`1/y<.811`$. Split at singleton ranks as before. Since $`0<D<5`$, some segment has $`d\le4`$ with $`d\ne0`$.

**Segment bound.** For any such segment, either its ratio is at most $`.811`$ or $`j=d\bmod 5`$ is nonzero and the ratio is at most $`T_j`$.

To see why this suffices, the other segments together have ratio at most $`R_{(D-j)\bmod 5}`$ by the addendum. Direct substitution gives

```math
                     T_j R_{(D-j)\bmod5}\le T_D .
```

Indeed $`R_0=1`$, and the nonzero-residue factors are at most $`.926`$. This settles $`j\ne D`$ for $`j=1,2,4`$ since $`.864\cdot.926<.811`$. For $`j=3`$ we have $`T_3 R_3=T_1`$, $`T_3 R_1=T_4`$ and $`T_3 R_4<T_2`$.

## Verifying the segment bound

The case $`d=3`$ follows from $`T_3=R_3`$, but we include it in the calculation for the poset application below. Lengths at most three follow directly from the short segments in the tower proof. Consider $`L\ge4`$. Write the intermediate rank sizes as a word. We apply the two end-pair bounds from the addendum, and use single transition norms in between.

If a size is at least five, the segment ratio is below $`.811`$. For an end pair $`1,p,q`$ with $`p\ge4`$ or $`q\ge5`$, its ratio is below $`.78`$ by (3) of the addendum. Indeed for $`p\ge4`$ maximize $`q/y^q`$ at three, and for $`p=2,3`$ with $`q\ge5`$ use the decreasing $`(q+3\binom p2)/y^q`$ starting at five. Any remaining size at least five touches two single internal transitions. Each has ratio below $`.89`$ by the two-row bound for sizes $`2,5`$ and the decreasing $`(u-1)/(2y^{u-3})`$ bound on the squared ratio for size sum $`u\ge8`$. Thus the two together give less than $`.89^2<.811`$.

For completeness we give a short finite calculation on the alphabet $`2,3,4`$. The [checker](boundary.py) reproduces the table using only integer and rational operations. The two end pairs $`1,p,q`$ in their respective inward directions have squared norm bounds

```math
        E(p,q)=\min(4q,q+3\tbinom p2).
```

For each single internal transition $`p,q`$ take the squared norm bound $`M(p,q)`$ from the tower proof. Explicitly for $`p\le q`$, use $`(q+1+\sqrt{(q-1)^2+4})/2`$ when $`p=2`$, using the next multiple of $`10^{-6}`$ above the square root; use four for $`p=q=3`$, and $`p+q-1`$ otherwise. Extend by symmetry.

Here is the enumeration rule. Track the product $`V`$ of squared norm bounds and the exponent $`e`$ such that the product of squared transition allowances is $`2^h y^e`$ after $`h`$ transitions. Start with each word $`pq`$, $`V=E(p,q)`$, $`e=2p+q-5`$ and $`h=2`$. From a prefix ending with $`q`$, try each letter $`p`$ in both ways.

* Close the segment with $`p,1`$, multiplying $`V`$ by $`E(p,q)`$, adding $`2p+q-5`$ to $`e`$ and two to $`h`$.
* Continue the prefix with $`p`$, multiplying $`V`$ by $`M(q,p)`$, adding $`q+p-3`$ to $`e`$ and one to $`h`$.

Retain only prefixes and completed words with $`V/(2^h y^e)>(811/1000)^2`$. This comparison is rational on raising to the fifth power. Every subsequent factor in this ratio is at most one, and internal factors are below $`.985^2`$, even with the stated rounding, so pruning is valid and the recursion terminates. Completed words have $`h=L`$, $`e=2S-3L`$. Up to reversal, the retained words with $`d<0`$ or $`d\in\{1,2,3,4\}`$ are shown below with the integer upper bound $`\lfloor\sqrt V\rfloor`$ in parentheses.

| $`d`$ | Intermediate rank sizes and count bounds |
|---|---|
| $`-9`$ | 33433 (72) |
| $`-4`$ | 3333 (24) |
| $`-3`$ | 33233 (40) |
| $`-2`$ | 332233 (66), 333 (12) |
| $`-1`$ | 3233 (18), 3322233 (107) |
| $`1`$ | 223233 (48), 233 (8), 323 (8) |
| $`2`$ | 2223233 (79), 2232233 (79), 2233 (14) |
| $`3`$ | 22233 (23) |
| $`4`$ | 222233 (37), 223 (6), 232 (6) |

For 222233 the first four ranks of size two yield path counts bounded in decreasing order by $`(5,3)`$, by the Fibonacci argument. The final two ranks of size three give at most two paths out of each vertex of the earlier of those ranks. Between them the two-by-three matrix has at most four ones, so the count is at most $`2(5\cdot3+3)=36`$.

Two further improvements will be useful below. The same argument for 22233 gives at most $`2(3\cdot3+2)=22`$. For 333 the bound twelve requires all three middle sets to have two incoming and two outgoing paths. Inside the four-dimensional interval they would have to avoid the missing first-rank coordinate and contain the coordinate omitted by the missing third-rank set. At most two pairs can do so. Hence eleven is an upper bound.

With these replacements, dividing each entry by $`B(L,S)`$ gives at most $`T_{d\bmod5}`$, as is also checked by taking tenth powers. This proves the segment bound and completes the three cases.

## Completing the poset range

Together with the addendum the following gives the maximum number of linear extensions of a poset with at most $`1+s`$ antichains throughout $`n\le s\le7n/3`$ (Question 8). For $`s\le 3n/2`$ use the elementary Johnson–Leader–Russell bound $`2^{s-n}`$ and a tower of singles and pairs, realized as an ordinal sum of antichains. For $`D=0`$ use whole three-cubes. The three boundary answers in the table for $`D=1,2,4`$ apply to posets as well. Indeed the four-coordinate segment is the ideal family with relations $`1\prec 3,4`$ and no others. The five-coordinate segment is the ideal family with relations $`1\prec 3,4,5`$ and $`2\prec 4,5`$. A one-cube is immediate. If the bound on antichains exceeds the entire lattice size, take the antichain poset.

For $`D=3`$, $`n=3`$ gives maximum three, since the antichain is forbidden and just one comparison suffices. For $`D=3`$, $`n=6+3k`$ with $`k\ge0`$, the poset maximum is

```math
                          22\cdot 6^k .
```

For attainment take a six-element poset given by $`1\prec 3`$, $`1,2\prec 4`$, $`1,2,3\prec 5,6`$ and no further relations except those forced by transitivity. Its intermediate ideal ranks are

```math
 (1,2),\quad(12,13),\quad(123,124),\quad
 (1234,1235,1236),\quad (12345,12346,12356).
```

There are fourteen ideals including the endpoints and $`8+8+6=22`$ linear extensions. Append $`k`$ three-element antichains by ordinal sum.

Thus the set-family maximum and the poset maximum genuinely differ at this boundary: for example, when $`n=6`$ and $`s=13`$, the set maximum is $`24`$ by (2) of the addendum and the poset maximum is $`22`$.

For the upper bound write $`T'_3=22/B(6,13)\in(.825,.826)`$. A family with fewer than $`1+s`$ ideals has ratio at most $`1/y<T'_3`$. Otherwise repeat the single-segment reduction at $`D=3`$. The sole improvement required in the segment bound is to replace $`T_3`$ by $`T'_3`$ for residue three. For long segments this follows from the table and the two improved bounds for 22233 and 333, since $`66/B(7,17)=11/B(4,10)=T'_3`$. A length-three segment with two and three interior sets in its respective ranks cannot arise in an ideal family. The omitted singleton would be the intersection of two present pairs inside the interval. The reversed case contradicts closure under union. All other short segments retain their previous bounds. If the chosen segment has residue three this suffices. For the other possible nonzero residues, its ratio times that of the remaining segments is at most $`.864\cdot.926<T'_3`$. Thus the stated maximum follows.
