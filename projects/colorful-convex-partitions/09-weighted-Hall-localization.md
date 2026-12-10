# Weighted simultaneous partitions localize the eight-group Hall failure

This proves a precise necessary condition for failure of support-based rounding at a two-weight fair division. The argument works in the full even saturated family (2r(k−2),2r−2,r+1,r+1), in R³, with r≥2, even though first-plane recursion can fail.

## Run a two-weight fair division

Let n=2r, with majority A and minorities B,C,D of the displayed sizes. Equalize total measure and A measure, and equalize the continuous cell functional

```math
F_t=(m_B-1)_+-t(m_C-1)_+-(1-t)(m_D-1)_+,\qquad 0<t<1.
```

Use Akopyan–Avvakumov–Karasev, [Convex fair partitions, Theorem 7.1](https://arxiv.org/abs/1804.03057), on small-ball measures and take limits. In a limiting cell the minor mass is exactly two, so at most one summand is active.

If the common functional value is zero, all cells are feasible and round exactly. It cannot be positive: that would force more than one B mass in all 2r cells. If it is negative, every cell is overfull in C or D; each of those colors can overfill in at most r cells, so there are exactly r C-dominant cells H and r D-dominant cells J. There are common overflows u,v>0 in those two respective blocks, with

```math
t u=(1-t)v,\qquad u,v\le 1/r.
```

Write the minor masses in H as (B,C,D)=(1−u−w,1+u,w), in J as (1−v−z,z,1+v). Then sum_H w=1−rv and sum_J z=1−ru. All B masses are strictly below one.

## Exact necessary Hall condition

Assume u,v<1/r. Make a bipartite point-to-cell-color network using positive limiting allocation as eligibility. To fit two minor witnesses per cell we need each point once and at most one point of each minor color per cell. The min-cut criterion is that for every subset P of minor points,

```math
|P|\le\sum_i\min(2, |M_i(P)|),
```

where M_i(P) is the set of colors of P with positive eligibility in cell i.

Call a selected color in M_i(P) primary if it is B or the dominant minor color of cell i. The other minor is secondary. Put b_H,b_J for numbers of selected B rows in H,J, b=b_H+b_J. Let a_C,a_D be the numbers of selected own-color rows for C,D respectively. There are K=b+a_C+a_D primary incidences, each of which contributes one to the right-hand side (at most two per row).

The number of selected C points is at most a_C, except that it can be r+1 when all C points are selected. Indeed for a_C≤r−1, their total mass in eligible rows is at most

```math
a_C(1+u)+(1-ru)=a_C+1-(r-a_C)u<a_C+1.
```

When a_C=r, it can exceed r in integral count only by containing all C points. The D argument is identical. If P contains B then its B count is at most b−1, since each B mass is <1. If P omits any of the three colors, there is no Hall failure: each color individually admits a matching to distinct cells (for C,D use the individual count inequalities just proved; all-in-stock C,D have at least r+1 eligible cells because the cross masses are positive), and any two such matchings use at most two places per cell.

For a three-color failing P, it follows that |P|≤K+1. Therefore failure requires selecting all of C and D, exactly b−1 B points, and receiving no extra capacity from any secondary incidence. Since the dominant color is always selected in its own cells, this last requirement says that **every cross-positive cell must also select B**. In the B-eligible cells, the deficit of their B mass from b is thus exactly

```math
b-\sum_{B\text{ eligible}}m_B
=b_Hu+b_Jv+(1-rv)+(1-ru)
=2-(r-b_H)u-(r-b_J)v.
```

A subset of b−1 B points is possible only if this is at most one. Hence a necessary condition for Hall failure at a strictly nonsaturated weighted zero is

```math
(r-b_H)u+(r-b_J)v\ge 1,
```

with the B-eligible rows including every cross-positive one.

Two consequences:

- If t<1/r and u<1/r, then v=t u/(1−t)<1/[r(r−1)]. Cross masses are positive in both directions, so b_H,b_J≥1 for a failing cut. The displayed left-hand side is at most (r−1)(u+v)<1. Thus there is no failure. In this parameter range, the only possible obstruction is exact concentration of all C into its r dominant cells, u=1/r (the reverse holds for t>1−1/r).
- At t=1/2 we have u=v<1/r. Failure requires b<r, so all cross-positive mass lies in fewer than r cells in total. For r=4, spreading cross-positive mass across four or more cells gives a full witness flow.

All these conditions concern positive limiting point eligibility and therefore suffice for exact rounding when met. They do not prove existence of a weighted zero avoiding the residual concentration. For example, with r=4 and u=v=1/5 the abstract mass conditions permit a Hall obstruction: concentrate each cross mass in one opposite cell (B masses there 3/5 and in other cells 4/5); a single B point eligible only in the two cross cells, together with all C,D points, gives a deficient cut. This is merely an abstract eligible-allocation example, not a geometric counterexample.
