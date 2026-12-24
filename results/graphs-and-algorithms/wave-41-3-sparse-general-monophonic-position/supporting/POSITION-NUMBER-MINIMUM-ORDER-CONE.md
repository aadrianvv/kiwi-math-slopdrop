# Minimum order for prescribed position numbers near the diagonal

> **Verification campaign (2026-12) — prior-work note:** the theorem below is contained in Tuite–Thomas–Chandran, *On some extremal position problems for graphs*, Ars Math. Contemp. 25 (2025) #P1.09 (arXiv:2106.06827), Theorem 2.7 and Corollary 2.9: for $`3\le a<b\le2a`$, $`\mu(a,b)=b+2`$ and a graph with $`(\mathrm{mp},\mathrm{gp})=(a,b)`$ and order $`n`$ exists if and only if $`n\ge b+2`$; the case $`(a,b)=(2,3)`$ (cycles, $`n\ge5`$) is also there. Their lower bound (Lemma 2.6) is the one-spare-vertex argument, and their graph $`\mathrm{Mas}(r,s)`$ (Lemma 2.5, range $`2b/3\le a<b`$) is essentially the two-hub construction below. This file is therefore an alternative write-up of a known result, on a smaller range. See [the review report](../../../../review/reports/wave-41-3.md).

Companion to 41.03, not a second credited complete answer. The source [Thomas–Chandran–Tuite–Di Stefano, Problem 5.2](https://arxiv.org/html/2012.10330#S5.Thmproblem2) asks for all orders supporting mp=a and gp=b. We determine every order when 0<d=b−a≤a/2, but not for all (a,b).

**Theorem.** For 2≤a<b≤3a/2, a connected graph of order n with (mp,gp)=(a,b) exists exactly when n≥b+2. The necessity also holds if disconnected graphs are allowed.

## Why one spare vertex never suffices

If a general-position set S occupies all or all but one vertex of a connected graph, the graph has equal general and monophonic position numbers. If S is the whole vertex set, any induced P3 would be a geodesic, so the graph is a clique. Otherwise write x for the outside vertex. The graph induced on S is a union of cliques, since it is induced-P3-free (take shortest paths inside its components). If there are multiple cliques, every member of each clique must be adjacent to x: if u is not, choose a vertex v in another clique and take a shortest u–v path. It must leave the clique of u by x, so some third member of S appears. Hence the graph is a union of cliques joined at the universal x; induced paths all have at most two edges and are geodesics. If there is only one clique, any induced path of length ≥3 uses at least three members of that clique, giving a chord. Again all induced paths are shortest, proving the claim. In a disconnected graph the two parameters add over components, so a deficit of at most one reduces to the connected cases above.

## Construction at the lower bound

Let d=b−a and t=a−d. For d=1 and a=2, the pentagon has mp=2, gp=3. Longer cycles have those same numbers for every length ≥5 (delete an unselected cycle vertex for mp; for gp, take three convexly spaced as equally as possible and use the four-gap upper bound of the companion proof).

For other parameters take a clique A∪B with |A|=|B|=d, two adjacent hubs x,y, and t independent vertices forming T. Join x to all of A and y to all of B, and join both hubs to every T vertex. There are b+2 vertices. The b vertices outside the hubs form a gp-set: all distances between different cliques of this set are exactly 2, and all distances inside its nontrivial clique are 1. No triangle of these distances has one distance equal to the sum of the others.

We verify that mp=a.

- The set A∪T of size d+t=a is an mp-set. A T vertex is simplicial and must be an endpoint of any induced path containing it. Two T vertices are false twins, and an induced path between them has only their one common-neighbor middle vertex. An induced path starting in T cannot contain two A vertices: it must enter A either via x (which sees every A vertex), or through B (which likewise sees every A vertex), giving a chord if it continues to a second A vertex. Finally three A vertices would give a chord.
- An mp-set containing neither hub lies in A∪B if it avoids T; otherwise it cannot meet both A and B, because for z∈T, u∈A, v∈B the path z–x–u–v is induced. Its size is at most max(2d,d+t)=a.
- If exactly x is selected and T is avoided, A and B cannot both be met (x–u–v is induced), giving size ≤d+1. If x and a T vertex are selected, at most one T vertex is selected (T–x–T), and no A vertex is selected (T–x–A). The size is at most d+2≤a. The same holds for y.
- With both hubs selected no A or B vertex can be selected, by the induced paths y–x–A and x–y–B. At most one T vertex is selected, giving size at most 3≤a.

Since mp=a<b and n=b+2, the one-spare-vertex obstruction proves that gp cannot exceed b. This proves equality.

For every larger order attach a path of the required length to any T vertex z. The enlarged graph leaves all simple paths between original vertices unchanged. In a position set of size ≥3 at most one vertex lies on the pendant path including z, since otherwise two lie on a shortest and induced path to any selected outside vertex; three on that path also fail. Replacing the sole chosen path vertex by z preserves exactly the validity of all relevant triples, in both directions. Thus the parameters are unchanged.

## Scope

This is a simultaneous sharp minimum-order result on an infinite two-parameter region of the published realization problem. It is not a full answer for b>3a/2. Keep as a companion to the distinct joint edge-minimum refutation rather than presenting it as another full solve. The original paper's realization proof uses half-wheels and does not provide the two-spare-vertex formula. No matching answer in this scope located in title, problem-number and keyword searches; priority remains provisional.
