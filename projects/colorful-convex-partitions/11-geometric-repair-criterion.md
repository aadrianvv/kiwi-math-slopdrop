# A witness-flow repair by merging the cross-color cells

> **Verification campaign (2026-12):** VERIFIED (a sufficient condition; the separation of the merged support is a hypothesis) — [report](../../review/reports/p1e.md)

This gives a sufficient geometric condition for repairing a bad simultaneous split of the saturated eight-group stock. It reduces the obstruction to whether an explicit set of cells can be coarsened while preserving separation. It does not show that such a coarsening exists on every input.

## Setup and statement

Take n=2r groups of size k in R³, saturated majority A of size n(k−2), and minority colors B,C,D of sizes 2r−2,r+1,r+1. Use the two-weight equal-functional construction. At a bad zero the limiting allocation has r cells H with C mass 1+u and r cells J with D mass 1+v, where 0<u,v≤1/r. All cells have majority mass a=k−2. Call a cell cross-positive if it has positive mass of the other minority (D in H or C in J). The remaining cells are pure: they have just their dominant minority and B, with respective masses (1+u,1−u) or (1+v,1−v).

Choose a set S of q cells to combine. Suppose S contains all cross-positive cells and at least one cell of each dominant type, and at most r−1 cells are left outside S. If u,v<1/r, the outside count can instead be at most r. Suppose the support union of S can be weakly separated by a hyperplane from the support of each outside cell, with every pair of outside cells retaining its limiting weak separator. Here support is the set of original points with positive limiting allocation to the cell, so a shared point can lie on the hyperplane. (It suffices, more strongly, to separate the whole union of the geometric cells in S from each outside cell.)

Then one can round to one colorful group in each outside cell and a feasible q-group instance in S. In particular at n=8 this completes the partition whenever 4≤q≤7, subject to the stated outside-count bounds, because those smaller three-dimensional counts are solved.

## Proof

Round the A allocations separately, with integer demand a at each outside cell and qa at the combined cell. The limiting fractional allocation is feasible, hence network integrality gives this exact assignment.

For the other colors, an outside cell needs one B and one of its dominant color. Fix a color and look at the outside cells requiring it. A point is forced outside if it is not eligible for any cell of S; otherwise it may go into S. Each subset of s relevant outside cells has at least s eligible points of this color: the corresponding fractional mass is at least s(1−max(u,v))>s−1. Also, at most s forced points have all their eligible cells in that subset, because their entire unit masses appear there and the fractional color mass is at most s(1+max(u,v))<s+1. These inequalities are strict by the hypotheses on outside count. There are no wrong-color eligibilities at outside cells, because they are pure.

By Hall there is a matching covering the relevant outside cells and another covering all forced points. These can be combined into one matching covering both sides' required vertices: starting with the former, switch along a symmetric-difference path starting at any missing forced point and ending at a point not used by the forced-covering matching. This preserves all covered outside slots and gains the forced point. Repeat as needed. Do this independently for B,C,D and send all unused points to S, for which they are eligible.

Write q_H,q_J for the numbers of C- and D-dominant cells merged into S, with q_H+q_J=q. The leftover minority counts in S are exactly

```math
B=q-2,\qquad C=q_H+1,\qquad D=q_J+1.
```

Because q_H,q_J≥1, each is at most q. This is precisely feasible for q groups with a A points and two distinct minority colors in every group. The chosen cap flow and the separation hypothesis give weak separation of the assigned sets. General position upgrades this to disjoint hulls, and refinement inside S finishes.

## Prior work and what is new

- **Not new.** The combination of the two Hall matchings is the Mendelsohn–Dulmage theorem (Canad. J. Math. 10, 1958); A rounding is network integrality; the weak-separator plus general-position step is the [common rounding step](README.md#two-common-elementary-steps); the counts 4–7 used at n=8 are the three-dimensional count chain (U1–U7 and [02](02-prime-groups.md)).
- **New here.** The merge criterion (all cross-positive cells inside S, at least one cell of each dominant type, outside count at most r−1, or r when u,v<1/r) and the exact leftover counts (q−2, q_H+1, q_J+1). It is the geometric form of pooling used in [13](13-anchored-pooling-obstruction.md) (one nonsingleton pool). No earlier statement was found (see the report).
- **Reproducibility.** No computation is used by the proof. The concrete instance in [12](12-geometric-bad-zero-and-repair.md) satisfies the hypotheses with q=5. In the verification campaign the support-level conclusion was tested for every admissible S on random abstract eligibility supports (scratch check, see the report).
