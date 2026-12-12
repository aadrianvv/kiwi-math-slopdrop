# Majority replication makes asymptotic balance enough

> **Verification campaign (2026-12):** VERIFIED (targeted read; no Lean) — [register notes](../../review/notes/p1-register-notes.md)

Applies to any saturated stock with a fixed set of minority points, in particular the remaining eight-group stock. It also makes first-cut obstructions persist at arbitrarily large group sizes.

## Setup
Let X be in general position in R^d (every at most d+1 points is affinely independent). A is one color with n a_0 points, and the remaining labeled points are fixed minorities. Specify a geometric template by positive integers q_1,...,q_s summing to n. Region j must contain a_0 q_j A points and specified acceptable minority counts (e.g. exactly two minorities per final group unit, capped at q_j per color). Its assigned set must have convex hull disjoint from all other assigned sets. One can allow any fixed finite list of templates.

For a new majority parameter a, replace each old A point by either floor(a/a_0) or ceil(a/a_0) points near it, choosing exactly n a in total. Keep minorities where they are. Take all added points distinct and in general position. The new demanded majority counts are a q_j, with unchanged minority counts/caps.

## Approximate large-instance solutions descend to exact small ones
Suppose along a sequence a→infinity with radii of the replication clusters tending to zero, there are geometrically separated assignments of the indicated minorities and A regions with |number of A points in region j minus a q_j|=o(a). Then the original instance has an exact solution of the same kind.

Pass to a subsequence so that the template and minority assignment are fixed. Every pair of regions has a strict separating affine hyperplane. Normalize its normal to length one; its offset can be taken between the bounded point sets. Pass to limits for all pairwise separators and for every point-to-region A count divided by a/a_0. The copies of an old A point have limiting supply 1. Its limiting allocation to a region is supported on the weak winning side of every corresponding pair separator, because any strict violation would eventually exclude that entire tiny cluster. Each region has limiting A demand a_0 q_j. The unchanged minority points lie on the appropriate weak sides.

The old-A-point to region graph therefore has an integral assignment by bipartite flow (unit point capacity and integer region demands). The old points so assigned, together with the old minorities, have disjoint hulls. For a pair of regions any hull intersection would have to be on their common limiting separator, and only original input points on that plane could participate in either convex representation. There are at most d such points, all affinely independent, so disjoint subsets of them have disjoint convex hulls.

Thus for the saturated eight-group stock it is sufficient to prove separated groups with **exact minority caps and counts but only a sublinear majority discrepancy** for arbitrarily large replications. The statement applies also to the 2+3+3 macro template. It does not remove the need to control geometry or the minority assignments.

## Uniform persistence of an obstruction at every sufficiently large size
Suppose instead the original X does not admit a specified template with exact majority quotas. Then for all sufficiently large a, uniformly over ways of choosing floor/ceil replication counts, a fixed small replication radius excludes that template, even with any prescribed o(a) majority error.

For a finite quantitative variant, normalize cluster masses by a/a_0. The sum of positive weight deviations from 1, equal to the sum of the negative deviations in absolute value, is D. If D<1, and the sum of normalized majority deficits of any subset of regions is <1−D, the same limiting support argument gives Hall for the original graph even before taking a→infinity. Indeed original Hall failure would produce a set of regions with integral demand exceeding the number of neighboring old clusters by at least one, but those neighbors' total scaled supply can exceed their number by at most D. For fixed error bounds with margin, if no positive-radius neighborhood excluded the template, take a contradicting sequence of neighborhoods shrinking to zero. The same compactness argument proves a uniform radius for an entire set of a values if the normalized errors and D stay bounded away from 1.

For the known 40-point binary obstruction, a_0=3. If m=floor(a/3), r=a−3m, then among the 24 original A points exactly 8r have m+1 copies. For r=1 or 2 the positive deviation sum after scaling by a/3 is D=16/a; for r=0 it is zero. Consequently one can choose a **single sufficiently small neighborhood radius** so that, for every a≥17 (group size k=a+2≥19), clipping a cluster cannot create a first feasible binary plane cut of any sizes q+(8−q). The exact base audit also has a strict regular eight-group solution. Preserve that solution in every enlargement by distributing the r extra copies among the three original A points in each solution group, and choose the radius small enough for its strict score comparisons. So for every k≥19 there are general-position inputs that really have a complete regular solution but can never start with a single plane, however unbalanced. For a multiple of three the no-cut conclusion holds with the same argument because D=0.

This is an obstruction to binary recursion, not a counterexample to the conjecture.

## Prior work and what is new

- **Not new.** Passing to limits of unit-normal separators of bounded sets, reading positive limiting allocations as weak-side eligibility, and rounding the limiting allocation by integral bipartite flow is the smoothing-and-rounding scheme of [Blagojević–Rote–Steinmeyer–Ziegler, arXiv:1705.03953](https://arxiv.org/abs/1705.03953), §§2–3, also used in the [common rounding step](README.md#two-common-elementary-steps); the Hall-type counting is standard. General position turning weak separation into disjoint hulls is the same step as there.
- **Overlap inside this edition.** The size transfer of the 40-point obstruction (every k≥19 and every k≡2 mod 3) is also stated in [04](04-no-binary-first-cut.md), via its uneven cloning; the threshold a≥17 is the same (deviation sum 16/a in units of a/3 copies here, 16/3 copies there).
- **New here.** The approximate-to-exact descent for a fixed finite template with exact minority assignments and o(a) majority error, and its quantitative form (deviation sum D<1 plus deficits below 1−D give a uniform radius). A targeted search (arXiv, Zenodo, MathOverflow; 2026-12) found no earlier statement of it; it is a methodological lemma, not a case of the conjecture.

## Reproducibility

No computation is used by the descent. The persistence paragraph uses the regular 40-point grouping and the no-first-cut certificate of [04](04-no-binary-first-cut.md); from this directory, `python3 checks/colorful-eight-regular-exact-replay-2026-12-05.py` and `python3 checks/colorful-eight-nonhierarchical-exact-replay-2026-12-05.py` (standard library, under 1 s each) print `feasible_count: 0` and the score margin 7131, respectively the 28 separations.
