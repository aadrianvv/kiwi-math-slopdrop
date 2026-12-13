# Large holes in even-dimensional k-convex point sets

> ✅ **Lean verification.** The [Lean theorems](../../../formalization/KiwiLean/R052.lean) cover the full ranked result. The [deletion proof](lean-proof.md) gives the general-position theorem for every $d\ge3$. The [ordered proof](lean-extension.md) also handles the plane and the [bounded-union extension without general position](nongeneric.md). [Replay](../../../formalization/replays/check-r052.sh).

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r052.md)

[Bárány and Károlyi, Theorem 14 and discussion](https://users.renyi.hu/~barany/cikkek/85.pdf) explain the obstacle to extending the odd-dimensional triangulation argument. A check of higher-dimensional hole papers from 2019–2026 included [Conlon and Lim](https://arxiv.org/abs/2108.07087) on hole-free supersets and [Balko, Scheucher and Valtr](https://arxiv.org/abs/2111.12533) on random sets. Neither gives the even-dimensional guarantee for $k$-convex sets considered here.

Pavel Valtr, [A Sufficient Condition for the Existence of Large Empty Convex Polygons](https://doi.org/10.1007/s00454-002-2898-x), *Discrete & Computational Geometry* 28 (2002), 671–682, conjectures immediately after Theorem 2 (page 2 of the [KAM-DIMATIA preprint](https://kam.mff.cuni.cz/kamserie/clanky/2002/s599.pdf); page 672 of the journal version, not checked against the journal) that his theorem holds in every dimension $d\ge2$. He proves it in the plane and in every odd dimension $d\ge3$. The proof below addresses the remaining dimensions.

**Theorem.** Fix $d=2m\ge4$, $k\ge0$ and $n$. Every sufficiently large finite set $P\subset\mathbb R^d$ in general position such that each simplex on $d+1$ points of $P$ contains at most $k$ further points of $P$ contains an $n$-hole. That is, there are $n$ points in convex position whose convex hull contains no further point of $P$.

All counts of points in a simplex refer to the ambient set $P$. General position means that every at most $d+1$ points are affinely independent. In particular no point of $P$ other than the vertices belongs to a proper face of a simplex on $P$.

In Valtr's terms the hypothesis says that $P$ is $k$-convex (no simplex determined by $d+1$ points of $P$ has more than $k$ points of $P$ in its interior), and an $n$-hole is a set of $n$ points of $P$ in convex position whose convex hull contains no other point of $P$. The theorem is therefore exactly the case $d$ even, $d\ge4$, of the statement Valtr conjectures for all $d\ge2$; together with his Theorems 2 and 3 it gives the conjecture in every dimension. No bound on the required size of $P$ is claimed.

## Cyclic sequences

Call an ordered sequence cyclic if the affine orientation of every increasing $(d+1)$-tuple has the same nonzero sign. Every sufficiently long sequence in general position contains an arbitrarily long prescribed cyclic subsequence by finite Ramsey. We recall two triangulations for a cyclic sequence of length $s\ge d+1$.

The hyperplane through any $d$ sequence elements has all remaining points in the same gap of the ordered indices on the same side, with the sign alternating across the chosen indices. Indeed, moving the test point into its sorted position in the determinant gives this rule. Consequently the facets avoiding the first element are exactly the unions of $m$ disjoint consecutive pairs among indices $2,\ldots,s$. To see this, every run of chosen indices between unchosen ones must have even length. The final run is even too since $d$ is even and the first index was unchosen. Conversely, such pairs give a supporting hyperplane. This observation also gives convex position, since each element belongs to a supporting facet obtained from $m$ disjoint consecutive pairs, allowing the first index as well.

Coning the facets avoiding the first element to that element triangulates the convex hull. Its simplices have the first element followed by $m$ disjoint consecutive pairs. The reversed construction has $m$ disjoint consecutive pairs followed by the last element. Each has
$$
 T(s)=\binom{s-m-1}{m}
$$
simplices, by counting their pair starts with successive starts at least two apart. Distinct simplex interiors in a triangulation are disjoint, and the boundaries add no further points of $P$. In particular the entire hull contains at most $kT(s)$ points of $P$ other than the sequence elements.

## The even positions determine each interior point

Fix a total order on $P$. For an increasing $(2m+1)$-tuple $I$ in a sequence write $f_a(I)$ for the $a$th point of $P$ in the interior of its simplex whenever present. By repeated finite Ramsey we may take an arbitrarily long prescribed cyclic sequence $X=(x_1,\ldots,x_s)$ in $P$ with these properties.

1. Every such simplex has the same number $c\le k$ of interior points.
2. For each $1\le a\le c$, equality $f_a(I)=f_a(J)$ depends only on the relative order and overlaps of the two tuples.

For the second property color subsets of each size at most $2(2m+1)$ by the finite table of all such equalities on the subset. All required lengths below are fixed before the original size of $P$ is chosen. If $c=0$, a triangulation already gives the desired hole by taking $n$ sequence elements, increasing $n$ to at least $d+1$ if necessary.

Fix $a$. Let $D$ consist of positions where changing that one entry of a tuple changes $f_a$. Property 2 makes this independent of the particular change. The value depends only on entries in $D$, since two tuples agreeing there are connected by valid single-entry changes elsewhere. For example, move first to their componentwise minimum from left to right, then to the second tuple from right to left.

We claim $|D|\le m$. If $f_a(I)=f_a(J)$, then every index of $I$ at a position in $D$ must occur somewhere in $J$. Otherwise realize the same joint order pattern twice with $J$ fixed and just this unshared index of $I$ changed, possible for $s\ge 2(2m+1)+1$. Property 2 would give the same value after changing an entry in $D$. Now vary each tuple position independently in its own successive block of $\lfloor s/(2m+1)\rfloor$ indices. Distinct choices at positions in $D$ yield distinct values by the preceding observation. All these points are nonvertices in the hull of $X$. Since the hull has at most $kT(s)$ such points, $|D|\ge m+1$ is impossible for sufficiently large $s$.

On the other hand $D$ meets each of the pairs of positions $(2,3),(4,5),\ldots,(2m,2m+1)$. Otherwise take two simplices of the first triangulation agreeing except for that pair, for which two different consecutive pairs can be used. They would have an interior point in common. The last triangulation similarly forces $D$ to meet $(1,2),(3,4),\ldots,(2m-1,2m)$. Thus $D$ is a vertex cover of the path on $2m+1$ positions of size at most $m$. The unique such cover is
$$
 D=\{2,4,\ldots,2m\},
$$
since the complement is an independent set of size at least $m+1$. This holds for every label $a$.

## Separation and a second count

Choose $m$ successive large disjoint blocks of indices in $X$, with one fixed index before the first block, between each two blocks, and after the last block. For a transversal of the blocks put its $m$ elements in the even positions of a tuple $I$ and the $m+1$ fixed elements in the odd positions. Consider $f_1(I)$.

Choose a hyperplane through $d$ elements of $X$, exactly one between the first two blocks and all the others before the first block. Leave enough indices for these choices. The first two blocks lie in opposite open half-spaces. No point $f_1(I)$ lies on the hyperplane by general position and convex position of $X$. By further Ramsey thinning we may assume that all $f_1(I)$ for these transversals are on the same side. For clarity, this can be arranged already in the initial extraction by recording, on each ordered subset of size at most $2d+1$, every orientation of $d$ of its elements against $f_1$ of a tuple from that subset. Choose the hyperplane indices distinct from the fixed odd indices. Their joint order with the tuple is then constant.

Choose one of the first two blocks on the opposite side to these interior points. Vary only the even entry in that block, fixing every other entry of $I$. Leave the first and last indices of the varying block unused as spare indices. Denote the resulting values by $y_i$, where $i$ is the varying index. They are distinct since that position belongs to $D$ for label 1. There is a fixed set $F$ of $2m$ elements of $X$ such that
$$
 y_i\in\operatorname{conv}(F\cup\{x_i\}).
$$
All $y_i$ lie strictly across the separating hyperplane from the varying block.

Choose by Ramsey a long subsequence $Y=(y_i:i\in B)$ of length $t$ that is cyclic and for which every simplex has the same number $c'$ of interior points of $P$. We can prescribe $t$ first, then make the original blocks sufficiently large. If $c'=0$ we are done. Otherwise the triangulation count gives at least $T(t)$ points in $P\cap\operatorname{conv}Y$.

Now $\operatorname{conv}Y$ lies in the hull of $F\cup\{x_i:i\in B\}$ and is disjoint from $\operatorname{conv}\{x_i:i\in B\}$. No element of $X$ can belong to $\operatorname{conv}Y$ since it is extreme in $\operatorname{conv}X$ and all $y_i$ are nonvertices there. Thus each point counted lies inside a simplex on $F\cup\{x_i:i\in B\}$, by triangulation and general position. It equals some $f_a(I)$ for such a simplex.

At least one even position of $I$ must come from $F$. Otherwise all $m$ even entries are from the varying block. No fixed entry can occur between them, as $F$ is outside that entire block. Only the two outside odd positions may need replacement. Replace both outside odd positions by the two spare indices of the varying block. The point $f_a(I)$ remains unchanged and is inside the hull of the varying block, a contradiction.

There are at most $k$ labels, each determined on the tuple by its even entries. Choosing one required member of $F$ and then the remaining even entries gives
$$
 |P\cap\operatorname{conv}Y|
 \le k(2m)\binom{t+2m}{m-1}.
$$
This is smaller than $T(t)$ for sufficiently large $t$, proving the theorem. $\square$

The [extension without general position](nongeneric.md) also treats finite unions of classes under closed-hull bounds.

## Prior work and what is new

**Credited ingredients.** The extraction of arbitrarily long cyclic sequences (vertex sets of cyclic polytopes) from large sets in general position is folklore; see [Bárány and Károlyi](https://users.renyi.hu/~barany/cikkek/85.pdf), Theorem 15. The facet description used above is Gale's evenness criterion for cyclic polytopes, and coning the facets avoiding a vertex from that vertex is the standard pulling (placing) triangulation. The overall strategy, homogeneous labels of interior points obtained by Ramsey's theorem and compared through two triangulations of a cyclic polytope, is Valtr's odd-dimensional proof (his Theorem 3 and Lemma 5); Valtr and Bárány–Károlyi both note that it fails in even dimensions because all triangulations of an even-dimensional cyclic polytope have the same number of simplices.

**What is new.** The writeup replaces the two-triangulation count by a support argument: the two lexicographic triangulations force every interior-point label to be determined exactly by the even positions of its tuple, and a separating hyperplane plus a second triangulation count on a derived cyclic sequence of interior points then gives a contradiction. This settles the even dimensions $d\ge4$ of Valtr's conjecture, and, in the [companion note](nongeneric.md), the even-dimensional case of his Theorem 6 (closed hulls, no general position, unions of boundedly many classes).

**Reproducibility.** The written proof below uses no computation. The alternative Lean proof and its replay are linked above.

**Literature.** [Valtr (2002)](https://doi.org/10.1007/s00454-002-2898-x) gives the planar and odd-dimensional cases (Theorems 2 and 3, and their strengthening Theorem 6 for $d=2$ and odd $d\ge3$) and explicitly conjectures the general-position result in all dimensions. The new cases are even dimensions at least four, including the extension of Theorem 6. The [2003 improvement](https://doi.org/10.1023/A:1025757808886) is planar. A [later use of the term $k$-convex](https://doi.org/10.1007/978-3-030-25005-8_4) concerns polygonizations. Searches of OpenAlex and Semantic Scholar citations, thesis records, DataCite, MathOverflow and GitHub, including Kiwi and solved-conjectures, found no earlier proof. Among the thesis abstracts checked, [Torra Clotet (2019)](https://hdl.handle.net/2117/166052) studies planar counting identities and [Nečada (2026)](https://openalex.org/W7171338786) studies Horton sets and grids. Literature searches targeted records through September 2026. Some requests were rate-limited and two older thesis links were unavailable, so priority remains uncertain.
