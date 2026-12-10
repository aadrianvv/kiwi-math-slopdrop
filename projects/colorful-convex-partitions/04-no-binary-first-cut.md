# Eight colorful groups may require nonhierarchical geometry

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p1c.md)

## Statement

*Conventions* ([Holmsen–Kynčl–Valculescu, Conjecture 3 and Lemma 4, arXiv:1602.02264](https://arxiv.org/abs/1602.02264)). A finite $`X\subset\mathbb R^d`$ is in *general position* if every at most $`d+1`$ of its points are affinely independent. A group is *colorful* if it meets at least $`d`$ color classes. A colored set of $`qk`$ points is *feasible for $`q`$ groups* if it can be partitioned into $`q`$ colorful sets of size $`k`$; by HKV Lemma 4 this holds iff $`\sum_c\min(\mathrm{stock}_c,q)\ge dq`$. A *feasible first plane cut* is an affine hyperplane containing no input point whose two open sides contain $`qk`$ and $`(n-q)k`$ points, $`1\le q\le n-1`$, each side feasible for its number of groups.

**Theorem.** (a) The explicit 40-point instance in the replay, in general position in $`\mathbb R^3`$ with color stocks $`(24,6,5,5)`$ and $`n=8`$, $`k=5`$, has two partitions into eight colorful groups with pairwise disjoint hulls (the second strictly regular), and has no feasible first plane cut. (b) For every $`k=3t+2`$ ($`t\ge1`$) and every $`k\ge19`$ there is a general-position instance in $`\mathbb R^3`$ with eight groups of size $`k`$ with the same two properties. (c) By the lift of [the companion note](06-three-group-obstruction-and-dimension-lift.md), for every $`d\ge3`$ and every $`k\in\{d-1+3t:t\ge1\}\cup\{k\ge d+16\}`$ there is such an instance in $`\mathbb R^d`$ with eight groups of size $`k`$.

This is an obstruction to proofs by repeated feasible plane cutting, not a counterexample to the conjecture.

5 December 2026. **Exact computational certificate.** There is an explicit 40-point configuration in general position in R³, colored with populations (24,6,5,5), that admits eight colorful hull-disjoint groups of five, but **no strict plane cut into two nonempty feasible subinstances**. This rules out every proof based solely on repeatedly making a feasible first plane cut (balanced or unequal). It does not rule out general convex partitions: an explicit one is certified here.

## The instance and what was checked

The accompanying standalone Python replay gives all 40 integer coordinates and the eight groups, labeled by point indices 0–39. Colors are A on indices 0–23, B on 24–29, C on 30–34, and D on 35–39. Each group has five points, including exactly three A and one each from two distinct other colors. The eight groups partition all indices. For each of the 28 pairs, the replay finds a hyperplane through three of their points with the two sets on opposite closed sides. The complete determinant check shows no four points are coplanar (all four-point determinants are nonzero, with minimum absolute value 300; three collinear points would also make some determinant vanish), so at most three affinely independent boundary points can be moved to their designated sides by an arbitrarily small affine perturbation. Thus the group hulls really are disjoint, not merely interior-disjoint.

Every colorful group can contain at most three A points, hence contains exactly three on any feasible eight-group partition of this configuration. If a plane cut separates q groups from 8−q, one side must contain exactly 5q points with 3q of color A; and each minor color may occur at most q on this side and at most 8−q on the other. The exact counts of distinct side sets having the right total and A count are as follows. None meets the minor color conditions. (By the count criterion, a side with exactly $`3q`$ A points is feasible for $`q`$ groups iff each minor color has at most $`q`$ points there, since the minor points on it number exactly $`2q`$.)

| q | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Side sets with correct size and amount of A | 37 | 61 | 83 | 340 | 83 | 61 | 37 |

## Why the enumeration is exhaustive

For any strictly separating plane, fix the two sign classes of the input points. Consider the closed cone of all plane coefficients (normal, offset) satisfying their signed weak inequalities. It is full-dimensional since the original strict separator is an interior point, and it is pointed since the affine span of the points is R³. On this cone, the sum of the signed evaluation functionals is positive away from zero. Intersecting with the hyperplane where that sum is one gives a compact polytope. At a vertex at least three independent signed point evaluations vanish. The corresponding plane therefore passes through exactly three points by general position and has every other input point strictly on its prescribed side. Enumerate all planes through triples and all assignments of the three boundary points. This includes every possible strict plane cut, and each enumerated assignment is realizable by a small affine perturbation. The replay uses integer arithmetic throughout, independent of how the coordinates and grouping were discovered.

## Strict regular certificate

A second, exact grouping of the same coordinates is given in [the regular checker](checks/colorful-eight-regular-exact-replay-2026-12-05.py). Its eight integer affine scores have minimum winning margin 7131 in the checker’s scaling. This verifies simultaneous regularity by a single affine maximum, without inferring it from pairwise separation. The [replication note](05-majority-replication.md) uses this second grouping when preserving regularity.

## Transfer to infinitely many group sizes

Replace each A point by a positive integer t of copies at nearby generic points, retaining the other colors, and set k=3t+2. The displayed nonhierarchical partition lifts by putting all copies in their original groups; its strict pairwise separations persist. If arbitrarily small perturbations admitted a feasible plane cut, a subsequence would limit to a plane on the original instance. A side with q groups contains exactly 3tq A copies, so the numbers of original A points strictly on and available on that side bracket 3q. Assign precisely 3q originals, including the forced ones, and keep the limiting minor assignment. The at most three boundary points can be perturbed to their assigned sides, producing a forbidden original feasible cut.

In fact the same works for every a=k−2≥17. Give each original A point floor(a/3) copies, and in each displayed group give one extra copy to a mod 3 of its three A points. Then each displayed group has a copies of A. The total positive weight deviation from assigning exactly a/3 copies to each original A is at most 16/3, and so is the total negative deviation. If a side's available number of original A points is below 3q, its copy count is at most a(3q−1)/3+16/3<aq. If its strict number is above 3q, its copy count is at least a(3q+1)/3−16/3>aq. Thus the same bracketing and contradiction apply. (The deviation of a group's three A points from $`a/3`$ each totals at most $`2/3`$ in each direction, so at most $`16/3`$ over the eight groups; the bracketing needs $`16/3<a/3`$.) This is a geometric obstruction to universal recursive plane cutting for all sufficiently large group sizes in this single eight-group family.

**Dimension transfer.** The saturated-profile dimension lift in [the companion three-group note](06-three-group-obstruction-and-dimension-lift.md) applies here as well. Embed the instance into a higher-dimensional base plane and add, for each new dimension, a new color of eight points at that coordinate's unit height, one above each original group. Increase group size by one per dimension. Saturation forces every group to contain exactly one of each new color. A limiting first plane cannot become orthogonal to the base plane: it must cross the original points and split every new-height color, forcing all normal components to vanish if the base component vanishes. Hence a feasible cut after arbitrarily small generic perturbations would restrict to a forbidden cut of the original instance. Thus the same nonhierarchical obstruction for eight groups occurs in every dimension at least three, and in infinitely many (indeed all sufficiently large) group sizes there.

## Prior work and what is new

As in [the three-group note](06-three-group-obstruction-and-dimension-lift.md): failures of balanced or proportional cuts for exact equal fractions of every color are known ([Akopyan–Karasev, arXiv:1203.5591](https://arxiv.org/abs/1203.5591); [Bereg et al., arXiv:1708.06062, §1](https://arxiv.org/abs/1708.06062)), and the separation and limiting arguments are standard. New here: an explicit regular eight-group 3D instance with no feasible first plane cut of any split size, and its transfers to infinitely many group sizes and all dimensions $`\ge3`$. Not a priority claim.

## Reproducibility

Part (a) is a finite computation and the replays are `THEOREM-CRITICAL`; (b) and (c) are proved by hand from (a). From this directory, standard library only:

| Command | Role | Expected output (tail) | Time |
|---|---|---|---|
| `python3 checks/colorful-eight-nonhierarchical-exact-replay-2026-12-05.py` | THEOREM-CRITICAL: general position, exhaustive first-cut enumeration, the first grouping and its 28 weak separators | `{'min_determinant': 300, 'cuts_with_exact_size_and_maj_counts': {1: 37, 2: 61, 3: 83, 4: 340, 5: 83, 6: 61, 7: 37}, 'feasible_count': 0}` / `Eight colorful groups and all 28 pairwise hull separations verified exactly.` | <1 s |
| `python3 checks/colorful-eight-regular-exact-replay-2026-12-05.py` | THEOREM-CRITICAL for the regular grouping: same enumeration plus integer scores | same dictionary / `All 8 groups are strictly realized by one power diagram; integer score margin 7131` | <1 s |
| `python3 checks/check-first-cut-independent.py` | independent re-check (verification campaign) using the general HKV count criterion on both sides of every plane-through-three-points pattern | `40-point instance: general position, both groupings valid, 3710 plane-cut side patterns of size divisible by 5, none feasible` | ~40 s |

