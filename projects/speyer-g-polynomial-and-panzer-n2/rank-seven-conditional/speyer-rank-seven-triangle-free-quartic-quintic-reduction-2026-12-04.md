# Rank-seven triangle-free binary quartic and quintic: only two spanning restrictions matter

4 December 2026. Working proof. This reduces the quartic and quintic for arbitrary ground size to two explicit families of completions. Combined with complete finite residual checks, it covers the small sizes listed at the end.

Let P be a connected binary matroid of rank seven, with girth at least four, and let M=P*. Work in the corrected [Fink–Shaw–Speyer flag formula](https://arxiv.org/html/2411.19521v2), Theorem 3.8 and Lemma 4.1. In degree i a potentially negative flag has r(M)−i proper flats, with terminal F, and upper block M/F. Put S=E−F, so (M/F)*=P|S. Because F is flat and M is coloop-free, P|S is loopless and coloop-free. Its components therefore each contain a circuit of length at least four, hence rank at least three. Negative signs require an even number of components with nonzero top factors. There are exactly two, with rank profile (3,3) or (3,4).

A simple triangle-free binary rank-three matroid has at most four points: for any point a, translate a sum-free set by a and it is disjoint from itself, giving at most half the 8-element vector space. A connected coloop-free rank-three restriction of girth at least four therefore has exactly four elements and is U_(3,4).

## The nonspanning profile cannot affect g₄ or g₅

For profile (3,3), S consists of two rank-additive 4-circuits, so |S|=8 and r_P(S)=6. By dual rank, F has nullity one in M. The lower flag intervals share this one unit of nullity, and their dimensions add. Any nonsingleton lower interval with a coloop has zero ordinary free-extension top (by its series/parallel factor, or the ordinary fixed-interval Chern description); all rank-one singletons are live. Thus at most one nonsingleton interval is live, and it must be a circuit matroid. More precisely, r(M)=n−7 and the number of lower intervals is n−7−i, compared with |F|=n−8; the unique nonsingleton block must therefore contain i elements and be a circuit of rank i−1. Its free extension has size i+1, corank two, and cannot have nonzero coefficient in degree i−1 when i≥4. Hence every negative with this rank profile vanishes at i=4 and 5.

## The spanning profile specifies the exceptional restriction

For profile (3,4), S spans P, so F is independent in M by dual rank. Every live lower interval must then be a singleton, whence |F|=n−7−i and |S|=7+i. The rank-four component of P|S has i+3 points. For i=4 or 5 this is seven or eight.

A simple triangle-free rank-four binary restriction with at least six points is affine. Indeed an odd circuit could only be a 5-circuit (circuit length≤5); its five columns and all ten pair sums are distinct, exhausting the nonzero vectors of the rank-four space. Every additional new point would form a triangle. Thus there are no odd circuits, so the parity functional assigning 1 to every column is well-defined and all columns lie in an affine hyperplane. With seven points it is the affine cube with one point removed, i.e. dual Fano; with eight it is the full affine cube AG(3,2).

Consequently:
- To prove g₄≥0 it suffices to check P containing Fano-dual direct sum U_(3,4) as a restriction. If no such restriction appears, every flag is already nonnegative.
- To prove g₅≥0 it suffices to check P containing AG(3,2) direct sum U_(3,4). If no such restriction appears, every flag is already nonnegative.

These structural restrictions hold without any bound on n. Also if P has no rank-additive pair of 4-circuits, neither exceptional restriction is possible and the earlier cubic connected/disconnected argument has no rank-six terminal, giving all three middle coefficients. For this last cubic claim use the exact vanishing of the top rank-two coefficient of the dual of the 6-point cube minus two, which is U_(2,3) with doubled parallel classes. The only possible disconnected flags then affect g₂, already in the general quadratic draft. No priority claim is made for this easy special consequence.

## Exhaustive finite checks and the full class result through 15 elements

For the quartic residual, the companion Fano-dual/4-circuit enumeration already checks g₄ for every triangle-free extension to 14 or 15 points, in 153 and 835 orbits, giving minimum 29 and 62 respectively. For the quintic residual, the affine-cube/4-circuit enumeration checks 2,376 and 45,816 allowed labelled additions, reduced to 12 and 53 orbits, giving g₅ minima 4 and 12 respectively. (The rank-seven restriction itself spans the ambient binary space, so every possible additional column is included before enforcing simplicity and no triangles.) Every generator is checked to be a linear automorphism of the fixed residual; the orbit representatives are exhaustive whether or not the listed group is maximal. All scores are exact cyclic-flat word counts.

Thus for connected triangle-free binary rank-seven matroids on 14 or 15 points, **all three formerly unresolved middle coefficients g₃,g₄,g₅ are nonnegative** in the combined proof: cubic by the earlier receiver theorem plus the finite complement check, quartic and quintic by the structural reduction here plus their complete residual checks. The first, quadratic, penultimate and top coefficients then give full positivity on this class using the existing published results and general coefficient drafts. The smaller-corank sizes are already covered by the existing corank-at-most-six drafts, if those are used. None of this covers arbitrary ground size with the exceptional restrictions, or an arbitrary rank-seven matroid containing triangles.

### Extension through 16 points

For the Fano-dual/4-circuit residual, complete 16-point verification uses 4,507 orbits of 7,725,704 allowed sets of five added columns. To avoid storing all labelled sets, extend the four-addition orbit representatives by one admissible point, then group these candidates under all six residual generators. Every five-addition orbit appears: delete one point, move the remainder to a four-addition representative, then move the deleted point along with it. All 4,507 scored representatives are connected, with minima (g₃,g₄,g₅)=(221,137,26). Script: shore-checks/verify_speyer_rank7_fano_residual_16.py. For the affine-cube/4-circuit residual, 591,584 allowed additions reduce to 228 connected orbits and yield minima (244,150,28). Hence the same full class result holds through 16 points. The separate direct proof of the triangle-free binary quintic has no size limit.
