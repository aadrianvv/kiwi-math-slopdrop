# All irreducible exact covering systems of length pqr

**Research draft, 12 December 2026.** [Kadosh and Schnabel, arXiv:2611.39050v1, Theorem A and Remark 3.3](https://arxiv.org/abs/2611.39050v1) give one family for every triple of distinct primes and an isolated example at length 30 outside the family. Here is a classification with an exact count. We also describe all possible sets of classes of any divisibility-maximal modulus having three prime factors, including arbitrary exponents. The two opposite boxes below are the diagonal boxes of [Łaba and Londner, Definition 5.1](https://arxiv.org/abs/2106.14044v3) in the related setting of translational tilings. Our argument directly determines the complementary classes.

An exact covering system partitions the integers into residue classes. Its length is the least common multiple of the moduli. A reverse split replaces all $s$ classes of modulus $sd$ above one class modulo $d$ by that class, where $s$ is prime. Irreducible means that no reverse split is possible.

## Classification

Identify the residues modulo $pqr$ with $X\times Y\times Z$ by CRT, in a fixed order of the three distinct primes. Choose any nonconstant maps $x:X\to\{0,1\}$, $y:Y\to\{0,1\}$, $z:Z\to\{0,1\}$. Use all the following classes, writing $x,y,z$ also for the values of these maps.

* Take the full $X$-lines where $(y,z)=(0,1)$.
* Take the full $Y$-lines where $(z,x)=(0,1)$.
* Take the full $Z$-lines where $(x,y)=(0,1)$.
* Take singletons at every point with $x=y=z$.

These give **every** irreducible system of length $pqr$, exactly once. In particular the number, with residues labelled and the order of the classes ignored, is
$$
(2^p-2)(2^q-2)(2^r-2).
$$

Indeed every nonconstant binary triple has exactly one cyclic transition from zero to one. The two remaining constant triples produce no full singleton line since all maps are nonconstant. None of the three families of lines fills a plane with parallel lines. This proves sufficiency.

For necessity we prove the following local fact. Partition a three-dimensional grid into coordinate flats (each coordinate fixed or free). Suppose at least one singleton occurs and no whole line consists of singletons. Then the partition has exactly the displayed form.

No plane can occur. Otherwise all tiles stay within slices parallel to that plane by disjointness. A slice containing a singleton then has only parallel lines and points, forcing an entire line of points. Every direction must occur among the lines, since if one direction were absent the same slice argument would apply. For each value of the $X$ coordinate at most one of the $Y$- and $Z$-line families can occur there, since they would intersect. At least one occurs there as well. Otherwise that slice has only points and intersections with $X$-lines. Every row and column must meet an $X$-line, which prevents either of the other directions anywhere in the grid.

Thus label an $X$ value by 1 when a $Y$-line occurs there, and 0 when a $Z$-line occurs there. Label the other two coordinates cyclically. These labels are nonconstant and uniquely determined. An $X$-line is possible only at $(y,z)=(0,1)$. At every such pair neither other direction is possible, so that line is compulsory. The same holds cyclically and proves the fact.

In an irreducible system of length $pqr$ there must be a singleton. Indeed if there were none, take any line. In a slice parallel to it, another line crossing its direction within the slice cannot occur. If all three line directions occur, the disjoint projections at each coordinate allow choosing a triple of values excluding all three directions simultaneously (choose an $X$ value supporting a $Z$-line, a $Y$ value supporting an $X$-line and a $Z$ value supporting a $Y$-line). This leaves a singleton, a contradiction. When a plane occurs or a line direction is missing, every tile stays in slices perpendicular to some coordinate, and each slice is a plane tile or a union of parallel lines. A parallel family filling a plane admits a reverse split, as does a grid entirely of plane tiles. This proves necessity.

## Arbitrary powers and other primes

Let $d=p^a q^b r^c$ with positive exponents be any divisibility-maximal modulus in an irreducible system, and set $g=d/(pqr)$. In each residue class modulo $g$ the $d$-classes are either absent or occupy exactly the two opposite boxes $x=y=z$ above, using the last digits at the three primes. Conversely **every** such nonempty choice of support occurs, independently across the $g$ grids, even with length exactly $d$.

For necessity use the digit representation modulo the length. Fix the low digits specifying the grid, and fix arbitrarily all digits beyond those of $d$, including digits at every other prime. The induced partition on the three varying digits is by coordinate flats. A tile giving a singleton must fix all three last digits, hence its modulus is divisible by $d$ and therefore equals $d$. A whole singleton line would give a reverse split in the original system, independently of the frozen higher digits. Now apply the local fact on every occupied grid. For sufficiency tile each occupied grid as in the classification and use one whole class for each unoccupied grid. Perform arbitrary reverse splits until irreducible. None can involve a $d$-class since these have no full line, and no new $d$-class can appear. This proves the claim.

In particular the possible multiplicities at $d$ are exactly sums of between one and $g$ terms of the form
$$
ijk+(p-i)(q-j)(r-k),\qquad 0<i<p,\quad 0<j<q,\quad 0<k<r.
$$

## The vanishing sum on each occupied grid is minimal

For a primitive $d$th root of unity, sum its powers indexed by the $d$-classes in one occupied grid. Up to a common factor this is a sum of products of three primitive prime-order characters, one per coordinate. The two opposite boxes cancel because each factor sum over a complementary set is the negative of the original.

Any vanishing subsum has an indicator array whose alternating sum on every two-by-two-by-two subgrid is zero. Indeed the tensor product over the rationals of the three prime cyclotomic fields maps isomorphically to the composite by the degree formula. In each factor the only rational relation on the powers is the all-ones relation, so subtracting the coefficients at two chosen positions defines a linear functional. Apply the three functionals in tensor product. Taking one point in each opposite box as opposite vertices gives equality of the two indicator entries, since the other six vertices have mixed labels. All entries on the boxes must therefore coincide. This proves minimality, including the example in Kadosh and Schnabel's Proposition 3.2.
