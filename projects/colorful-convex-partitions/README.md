# P1. Colorful convex partitions

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 41** — 7 chapters.

Prime-group profiles and further composite cases give a substantial partial result. The general composite problem remains.

[Supporting notes, data and checks](../../integration/FILES.md#p1)

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 4. Flagships** (1) | | | |
| **1075.** | [Prime-group colorful partition theorem](../../projects/colorful-convex-partitions/02-prime-groups.md) | P1a | 🟡 | [✓](../../review/reports/p1a.md#5-prior-work) |
| | **Tier 5. Major advances** (1) | | | |
| **1657.** | [Composite group counts in three dimensions](../../projects/colorful-convex-partitions/README.md#theorem-register) | P1b | 🖥️ | [✓](../../review/reports/p1b.md#5-prior-work) |
| | **Tier 6. Strong general results** (3) | | | |
| **1719.** | [Clustered-majority theorem](../../projects/colorful-convex-partitions/01-clustered-majority.md) | P1d | ⚙️ | [✓](../../review/reports/p1d.md#5-prior-work) |
| **1735.** | [First-cut obstructions for colorful convex partitions](../../projects/colorful-convex-partitions/06-three-group-obstruction-and-dimension-lift.md) | P1c | 🖥️ | [✓](../../review/reports/p1c.md#5-prior-work) |
| **1755.** | [Prime-power colorful partitions by splitting a color into digit packets](../../projects/colorful-convex-partitions/p1g-prime-power-partitions.md) | P1g | ⬜ | [✓](../../review/reports/r165.md#5-prior-work) |
| | **Tier 8. Strong specialized results** (1) | | | |
| **1860.** | [Stock conditions, supercell rounding and bridge criteria](../../projects/colorful-convex-partitions/21-remainder-closure.md) | P1e | ⚙️ | [✓](../../review/reports/p1e.md#5-prior-work) |
| | **Tier 14. Companions and limited advances** (1) | | | |
| **2026.** | [Barriers to local repair](../../projects/colorful-convex-partitions/19-characteristic-barrier.md) | P1f | 🖥️ | [✓](../../review/reports/p1f.md#5-prior-work) |

---

<!-- original project guide -->

> **Project ID:** `P1` · **Shelf:** Deep Project Packet · **Field:** Discrete geometry and tilings
> **Primary Source:** [Holmsen–Kynčl–Valculescu (2016), Conj. 3 (arXiv:1602.02264)](https://arxiv.org/abs/1602.02264)
> **Verification Status:** 🖥️ Computer-assisted in part; computations bundled inside packet · Lean 4 not started
> **Release Scope & Prior-Work Credit (2026-12-09 Literature Review):** No earlier source located for arbitrary feasible finite profiles for every prime. Novelty credit is explicitly removed for d=2, p=2, mergeable low-color cases, and inherited portions of the 3D ledger (crediting Holmsen–Kynčl–Valculescu 2016, Blagojević–Rote–Steinmeyer–Ziegler 2017 Thm. 4, Kano–Kynčl 2015 Thm. 4, continuous analogue 2019, and noting Holmsen–Lee 2024 gives common-intersection Tverberg, not disjoint hulls). First-cut obstructions obstruct a proof strategy, not the underlying existence conjecture. Unrestricted composite n is NOT claimed.

---

# Colorful convex partitions: signed-off proofs

A finite set of points in general position in `R^d` has `nk` points, with `k≥d`. General position means every set of at most `d+1` points is affinely independent. A colorful group has size `k` and uses at least `d` colors. The [Holmsen–Kynčl–Valculescu problem](https://arxiv.org/abs/1602.02264) asks whether every combinatorially feasible input admits `n` colorful groups with pairwise disjoint convex hulls.

This edition contains the proofs approved in the audit, with their actual hypotheses. It makes no priority or peer-review claim. The unrestricted conjecture is not asserted.

## Theorem register

| Result | Scope and proof |
|---|---|
| Clustered-majority theorem | [All group counts in three dimensions](01-clustered-majority.md). Fixed saturated minority stock and a common center in the stated radial general position; up to one group's quota of majority points may be arbitrary outliers. |
| Prime group theorem | [Every prime group count](02-prime-groups.md), all dimensions, sizes and feasible palettes. [Single power diagram](03-generic-power-diagrams.md) under the stronger genericity specified there. |
| Plane recursion fails | [Exact regular eight-group example and size transfer](04-no-binary-first-cut.md); [minimal three-group example and dimension lift](06-three-group-obstruction-and-dimension-lift.md). Each is a positive partition result with a negative first-cut result, not a counterexample to existence. |
| Replication | [Approximate-to-exact majority transfer](05-majority-replication.md) for a fixed finite template and exact minority assignments with sublinear majority discrepancy. Its persistence part gives the same size transfer of the eight-group obstruction as [04](04-no-binary-first-cut.md). |
| Three-dimensional count coverage | All sizes for 1–7, 10–15, 30 and every prime or twice a prime; for group size three, 1–15 and 30 plus all primes and twice-primes. Palettes with two heavy colors (BRSZ Theorem 4) and rainbow palettes merging to four colors (Kano–Kynčl Theorem 4) are prior; new are the single-heavy palettes at k≥4 and the five-class rainbow palettes. See dependency chain below. |
| Further sufficient stock conditions | [Whole-color ray packing at prime powers](U8-prime-power-ray-packing.md); [signed two-witness criterion for arbitrary group count](08-signed-witness-criterion.md). Uses Akopyan–Avvakumov–Karasev Theorem 7.1 (any n) and Karasev–Hubard–Aronov Theorem 1.10 (prime powers); the k=d cases are Kano–Kynčl Theorem 4, and the r=2 family of U8 is contained in the all-count families of 08. |
| Saturated eight-group geometry | [Fifteen exact palette certificates](U2-four-groups-all-sizes-and-eight-reduction.md) give eight groups at every size k≥4 for every single-heavy four-color palette except (8k−16,6,5,5) (13 of the 15 profiles are also in the families of [08](08-signed-witness-criterion.md)); for (8k−16,6,5,5) only sufficient conditions: intersecting hulls of the two five-point colors (U2) or the [near-separation criterion](18-near-separation.md). [Planar 2+3+3 minority split](17-planar-minority.md); its clustered three-dimensional consequence is a special case of the clustered-majority theorem. |
| Rounding and its limits | [Weighted Hall localization](09-weighted-Hall-localization.md), [one-pair combinatorial pooling](10-combinatorial-pooling.md), [geometric repair criterion](11-geometric-repair-criterion.md), [exact bad diagram that admits a repair](12-geometric-bad-zero-and-repair.md), [anchored obstruction](13-anchored-pooling-obstruction.md), and [valid solution in a different chart](14-obstructed-chart-with-valid-solution.md). |
| Limits of particular techniques | [Local-cloning characteristic barrier](19-characteristic-barrier.md) and [contact-only repair obstruction](20-first-contact-obstruction.md). |

The count proof chain is: [weighted bisection at size four](U1-weighted-bisection.md) then [four groups at all sizes ≥4](U2-four-groups-all-sizes-and-eight-reduction.md), alongside four rainbow groups ([Kano–Kynčl, Theorem 4](https://arxiv.org/abs/1503.06856); alternative proof in [U3](U3-four-rainbow-groups.md)); [prime supercells](U4-prime-supercells.md) for twice-prime counts at sizes ≥4; [selective slack](U5-selective-slack.md) for fifteen; [factor switching](U6-factor-switching.md) for the other listed composite reductions, and [graph-braid caps](U7-eight-rainbow-groups.md) for eight rainbow groups. Count 1 is trivial; 2, 3, 5, 7, 11 and 13 are prime.

## Two common elementary steps

**Count criterion.** With color stocks c_i, combinatorial feasibility is equivalent to `sum_i min(c_i,n) ≥ dn`. Necessity follows by choosing d distinct-color witnesses per group; each color provides at most n witnesses. Conversely take exactly dn representatives with each color used at most n times, put them in consecutive color runs, and deal cyclically into the n groups. Each group receives d representatives, all different colors because no run wraps back to the same group. Fill the remaining slots arbitrarily. A feasible whole-color merger can be undone: points with distinct merged colors have distinct original colors.

**Integral rounding from limiting allocations.** Suppose each point has unit mass and eligibility for exactly the cells to which it has positive allocation in a limiting fractional partition. Cell j has an integer target k_j, an integer color cap c_j on its witness flow, and witness target w_j; suppose its total allocated mass is k_j and its capped color mass is at least w_j−δ_j where δ_j≥0. If the total loss `sum_j δ_j < 1`, the limiting allocations round to full integer targets with adequate witnesses. Construct a flow from unit-capacity points to their eligible cell-color nodes. Each such node can route to the cell's witness lane up to c_j and can send remaining flow to its filler lane; the sink arcs of the lanes have capacities w_j and k_j−w_j. In each cell, send the minimum of its capped mass and w_j through the witness lane, then fill the filler lane out of the remaining allocated mass. This fractional flow has value at least `sum_j k_j−sum_j δ_j > sum_j k_j−1`. Every capacity is integer, so an integral maximum flow reaches the full value, saturating both lanes in each cell. In an ordinary group use c_j=1 and w_j=d; in a q-group supercell use c_j=q and w_j=dq, which ensures the count criterion after assignment. This is a feasibility argument, not rounding the coordinates of the fractional solution.

For pairwise limiting separation, take unit normals for the separators of the smoothed cells; their offsets are bounded because each cell has a positively eligible point on each side (see [02](02-prime-groups.md)), and pass to limits on all finitely many pairs. Any positively eligible original point is on the corresponding closed side because a strict violation would eventually exclude its small ball. If two disjoint assigned sets had intersecting convex hulls, the intersection would be on their common limiting separator and in the hull of each set's boundary points. Those are disjoint subsets of an affinely independent set, so their hulls are disjoint.

The [remainder closure ledger](21-remainder-closure.md) records the verified scope of the [continuation theorem](15-connected-family-reduction.md), [fractional three-region criterion](16-fractional-three-region-reduction.md), [nonsymmetric bridge theorem](10b-bridge-reduction.md), and the exact two-center sample check.

See [AUDIT.md](AUDIT.md) for the exact replays and validation scope, and [PRIORITY.md](PRIORITY.md) for the targeted primary-literature comparison.
