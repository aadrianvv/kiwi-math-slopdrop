# Graph braid groups give a halfspace lemma with arbitrarily many colors

> **Verification campaign (2026-12):** VERIFIED (as part of the three-dimensional count chain, group P1b) — [report](../../review/reports/p1b.md)

This settles the eight-group rainbow problem in R³, including the five-color profile not covered by the hamburger theorem. It does not settle eight groups with group size at least four.

## Arbitrary-palette cap theorem in R³

Let X be in general position in R³. The first argument also works in any dimension d≥3, and the second with the larger total bound stated below. For an integer t≥1 the following two conditions each guarantee a strict halfspace containing exactly 3t points with at most t points of any one color:

1. |X|≥6t and every color has at most 2t points;
2. |X|≥6t+2 and every color has at most 2t+1 points.

The number of colors is unrestricted. In both cases the same statement holds with a target T and possibly different positive integer quotas a_i, if the sum of any three potentially marked quotas is at least T. Replace 6t by 2T and the stock bounds by 2a_i or 2a_i+1 respectively. The second version also extends through dimension d≥3 with |X|≥2T+d−1; the first has no extra dimension-dependent size requirement.

Smooth each point into a unit-mass small ball. For each unit vector u, take the cap in that direction of continuous total mass T; its color mass vector x(u) is continuous (any interval of admissible offsets has zero mass of each color in its intervening slab). The opposite cap x(−u) has disjoint mass.

If a sequence of radii tending to zero has caps with every x_i≤a_i, pass to a limiting plane and allocation. It has at most d affinely independent boundary points. The fractional selection on that boundary satisfies the integer color caps and integer total, so there is an integral selection satisfying both. Prescribe signs for the selected and unselected boundary points by a small affine perturbation. This gives the desired strict cap.

Otherwise, for every sufficiently small radius, every orientation has a positive excess above quota. Normalize z_i=(x_i−a_i)_+ by its sum to obtain a continuous point f(u) on the complete graph L on the colors, viewed as the one-skeleton of the simplex. At most two entries can be positive by the quota-sum hypothesis. We show f(u)≠f(−u) for sufficiently small radii. Then

```math
u\longmapsto(f(u),f(-u))
```

would be an equivariant map from S^(d−1), and hence from a great S², to the ordered two-point configuration space of L. No such map exists.

### Why antipodal equality cannot occur

In the first version, the same argument extends verbatim from $`|X| = 2T`$ to any $`|X| \ge 2T`$ (only disjointness of opposing caps of mass $`T`$ requires $`|X| \ge 2T`$); the supports of the two arrays are disjoint, since a common positive index would require more than 2a_i copies of that color. In the second, if equal normalized excesses occur arbitrarily close to radius zero, pass to limits of those antipodal pairs. In each limiting cap the excess norm is at least one: if any forced count exceeds quota it exceeds it by at least one; otherwise the sum of capped available counts is at most T−1, because with more capacity an exact cap could be rounded. The capped fractional counts cannot exceed those capacities. The normalized excesses thus still agree in the limits.

Each common marked index has combined excess at most one by its global cap 2a_i+1. The two gaps of at least one and the fact that there are at most two common indices force exactly two, with excess 1/2 in each cap and full exhaustion of the two corresponding color stocks. If the limiting cap planes are distinct, any point of an exhausted color belongs fully to one cap or the other (there is no middle mass of that color). The nonintegral cap counts are impossible. If the planes coincide, all |X|−2T middle mass lies on their common plane, and at least one point of each exhausted color also lies there because its cap total is nonintegral. These two colors contribute no middle mass, so the plane contains at least |X|−2T+2>d distinct points, again impossible.

### Why the graph obstruction holds even for nonplanar graphs

The unordered configuration space of two distinct points of a finite graph has torsion-free fundamental group. This standard graph braid group result follows from the asphericity theorem of [Ghrist](https://arxiv.org/abs/math/9905023) (Theorem 3.1: the ordered configuration space of a graph is a K(π,1); Corollary 3.2: its pure braid group is torsion-free) and its finite-dimensional model. The unordered space is the quotient of the ordered one by the free swap, so it has the same higher homotopy groups and is aspherical; being homotopy equivalent to a finite-dimensional complex, its fundamental group is torsion-free. Equivalently, subdivide if needed, use Abrams's deformation retract to the discrete configuration space, and note the latter is a nonpositively curved square complex: the vertex link is a simple bipartite graph of elementary moves of the two distinct particles, with edges corresponding to disjoint pairs of moves. The universal cover is CAT(0), so a nontrivial finite-order deck transformation is impossible.

An equivariant sphere map would induce a map from RP² to the unordered configuration space. The nontrivial loop in RP² is the projection of a path from u to −u, and its image lifts in the ordered cover to a path joining a configuration to its swap. The image loop is therefore nontrivial. But the induced element has order dividing two, which is impossible in the torsion-free fundamental group. This proves both versions of the cap theorem.

## Eight rainbow triangle groups in R³

The input has 24 points, each color population at most eight. Merge color classes whenever their sum is at most eight, preserving feasibility for rainbow triples. The terminal palette has at most five classes, as otherwise three disjoint pairs would each sum to more than eight. With at most four colors the published [Kano–Kynčl hamburger theorem, Theorem 4](https://arxiv.org/abs/1503.06856) applies directly.

With five colors the smallest class is at least four: if it were at most three, the other four would each be at least six and the total would exceed 24. If the smallest is at least five the total also exceeds 24. Thus, by the no-merge condition, the only palette is (5,5,5,5,4). Apply the graph cap theorem with t=3. It cuts off nine points with every color count at most three, giving three feasible groups. The other fifteen points have every color at most five, giving five feasible groups. The all-prime theorem refines both sides. Undo the whole-color mergers. This covers all eight-group rainbow instances in 3D.

More generally, whenever n=q+r with q≤r and both group counts already solved in R³ at group size three, this gives the n-group result for any palette with maximum color population at most min(2q,r), including arbitrarily many colors. This reduction is not specific to a prime first-stage group count.

## Prior work and what is new

Torsion-freeness of graph braid groups is known ([Ghrist, Theorem 3.1 and Corollary 3.2](https://arxiv.org/abs/math/9905023); Abrams, PhD thesis, UC Berkeley 2000). Palettes with at most four classes are [Kano–Kynčl, Theorem 4](https://arxiv.org/abs/1503.06856). New here: the cap theorem for an arbitrary number of colors (by the antipodal map to the two-point configuration space of the color graph) and its application to the five-class palette (5,5,5,5,4), the only rainbow eight-group palette in R³ not reducible to Kano–Kynčl. The register uses only the first version of the cap theorem (t=3); the second version was read for coherence only in the 2026-12 review.
