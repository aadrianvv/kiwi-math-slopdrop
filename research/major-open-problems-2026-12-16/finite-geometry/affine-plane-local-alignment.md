# Local alignment of partial affine planes by uniform partitions

This is a structural obstruction to coset-switching constructions, not an unrestricted completion threshold. The point set has size $q^2$, $q\ge2$; each line has size $q$ and distinct lines meet in at most one point. A partition will always mean one into $q$ cells of size $q$. Two partitions are orthogonal if each pair of cells from the two partitions meets in one point.

## 1. Uniform-intersection families

Suppose each original line belongs as a cell to some partition in a system satisfying:

> For each pair of partitions, all their nonempty cell intersections have the same size, which may depend on the pair.

This includes, in particular, any family of blocks of imprimitivity of any one transitive permutation group on the points. Indeed the images of one such block form a partition preserved by the group, and any nonempty intersection can be moved to any other by taking one of its points to a point of the target intersection. Thus arbitrary left cosets of arbitrary subgroups of a fixed group of order $q^2$ are covered; neither normality nor commutativity is required, and the original lines need not form an invariant family. Arbitrary affine subspaces over a common finite field of the required sizes are a special case.

**Theorem.** Under the displayed hypothesis either of the following suffices for completion:

1. There is one full point (a point of valency $q+1$).
2. Every point has valency $q$.

In (2) the completion is unique. In particular any family under this hypothesis with at least $q^2$ lines completes uniquely: the sum of valencies is at least $q^3$ and none exceeds $q+1$; if there is a full point and not all valencies are $q$, use (1) and the uniqueness observation below.

For (1), fix a full point $x$. The lines through $x$ belong to $q+1$ pairwise orthogonal partitions, by uniform intersections of size one at $x$. These partitions give an affine plane. Given an original line $L$ avoiding $x$, take one of its assigned partitions and let $H$ be its cell through $x$. If a pencil line meets $H$ in more than one point it is disjoint from $L$, again by uniformity. There is exactly one pencil line disjoint from $L$, since each point of $L$ has its own join to $x$. The pencil partitions the points away from $x$, so $H$ equals that one disjoint line. Its assigned partition is the corresponding pencil partition because two partitions with the same cell coincide under uniformity. Thus $L$ too belongs to this plane.

For uniqueness in the stated consequence with at least $q^2$ lines, a completion adds at most $q$ lines; each such line contains at least one point on no other added line, of original valency $q$. At that point the line is forced, consisting of the point together with all its unjoined neighbors.

## 2. A valency-$q$ pencil and its virtual direction

First recall the classical deficiency-one net argument. Any $q$ pairwise orthogonal partitions of these points complete uniquely by one additional partition. Indeed for any point $x$ let $T_x$ consist of $x$ and its $q-1$ unjoined neighbors in the net. Any line of the net avoiding $x$ is disjoint from exactly one pencil line, its own parallel, and hence meets $T_x$ just once. The same is true of any line through $x$. Thus no pair within $T_x$ is joined in the net, so $T_y=T_x$ whenever $y\in T_x$. The sets $T_x$ give the additional partition.

Now assume every point has valency $q$. At each $x$, its $q$ lines belong to pairwise orthogonal partitions. Call these the active partitions at $x$; the argument above supplies a virtual one, forming together an affine plane that may a priori depend on $x$. Its virtual cell $T_x$ through $x$ consists exactly of $x$ and its unjoined neighbors **in the original structure**. In the vector-space interpretation the local pencil gives a partial spread of deficiency one; its completion is classical. Neither that step nor the ordinary net result is claimed as new. Compare [Bruck, *Finite nets II* (1963)](https://msp.org/pjm/1963/13-2/pjm-v13-n2-p05-p.pdf) and [Govaerts, §4.1 on classical partial spreads and lower bounds for the deficiency of maximal partial spreads](https://cage.ugent.be/geometry/Theses/60/govaerts.pdf#page=69). What is needed here is consistency between different pencils despite using only *some cells* of each partition.

Fix a partition $D$ used by an original line. Write $b_i$ for the size of its nonempty cell intersections with active partition $i$ at $x$. It also has a constant nonzero intersection size with the virtual partition, namely
$$
                       a=q-\sum_{i=1}^{q}(b_i-1).
$$
Indeed, for any cell of $D$ and any point in it, precisely $\sum_i(b_i-1)$ other points of that cell are joined to it by active partitions. The remaining points, including the point itself, are in its virtual cell. Also
$$
                a b_i\le q,\qquad b_i b_j\le q\quad(i\ne j).
$$
For example a cell of $D$ meets $q/a$ virtual cells and $q/b_i$ cells of partition $i$, and is determined point by point by the two cell labels. Thus $q\le(q/a)(q/b_i)$; the other inequality is identical.

Say $D$ is absent at $x$ if it is neither active nor virtual there. In this case $a<q$, since $a=q$ forces equality of partitions. Choose an original line $L$ from $D$. It avoids $x$: otherwise its own active partition would equal $D$. Every active index with $b_i>1$ has its pencil line disjoint from $L$, by original linearity. Exactly $|T_x\cap L|$ active pencil lines are disjoint from $L$, since each other point of $L$ has its own active join to $x$. Thus for $t=\#\{i:b_i>1\}$ we have
$$
  t\le |T_x\cap L|\le a,\qquad
  q-a=\sum_i(b_i-1)\le t(q/a-1).
$$
Hence $t=a=|T_x\cap L|$ and every $b_i>1$ equals $q/a$. If $a=1$, the sole such $b_i$ equals $q$, giving $D$ active after all. Therefore $a\ge2$; using two indices gives $(q/a)^2\le q$, that is,
$$
                        |T_x\cap L|\ge\sqrt q.
$$

By symmetry of being unjoined, $\sum_{x\notin L}|T_x\cap L|=q(q-1)$: each point of $L$ has $q-1$ unjoined neighbors and none on $L$. Consequently $D$ is absent at at most $\sqrt q(q-1)$ points. Any two used partitions are together in some local plane, since
$$
                 2\sqrt q(q-1)<q^2 \qquad(q\ge2)
$$
(the difference after division by $\sqrt q$ is positive, equivalently $u^3-2u^2+2>0$ for $u=\sqrt q\ge\sqrt2$). Thus the distinct used partitions are pairwise orthogonal. There are at least $q$ of them from any pencil, and at most $q+1$ by counting pairs. They give a completion directly or by the deficiency-one argument. Uniqueness was proved in §1. $\square$

## 3. A synthetic weakening with no common partition system

Assume every point has valency $q$. At each $x$ suppose there is a choice of $q$ pairwise orthogonal partitions whose cells through $x$ are the given pencil. **There need be no agreement between the choices at different points.** For a line $L$ avoiding $x$, let $\tau_x(L)$ count those pencil lines through $x$ meeting $L$ whose corresponding partition is *not* transverse to $L$ (a transverse partition meets $L$ once in every cell).

**Criterion.** If the choices satisfy, for every $L$,
$$
               \sum_{x\notin L}\tau_x(L)
                 < \frac{q^2\lceil\sqrt q\rceil}{3}-q(q-1),
$$
then the plane completes uniquely. In particular, uniformly $o(q^{5/2})$ failures per line suffice asymptotically; zero failures suffice for $q\ge5$.

Complete each local pencil as in §2. A $q$-point subset that is not a line of an affine plane determines at least $1+\lceil\sqrt q\rceil$ secant directions. Indeed if the maximum collinear subset has size $u$, a point off it sees $u$ distinct directions in addition to its direction. On the other hand each direction covers at most $q(u-1)/2$ pairs, giving at least $(q-1)/(u-1)$ directions in all. If $u<\sqrt q$, the latter exceeds $\sqrt q+1$, and otherwise the first estimate suffices.

If $L$ is absent as a line in the local completion at $x$, then $x\notin L$ and at most $1+|T_x\cap L|+\tau_x(L)$ directions can be secant to it: the virtual one, those with pencil lines disjoint from $L$, and the counted failures. Hence its number of absences is less than $q^2/3$ by the incidence count in §2. Every three original lines occur in one common local plane, forcing parallelism (equality or disjointness) transitive. Each line is disjoint from exactly $q-1$ others by the valency count, so its class consists of $q$ disjoint lines. These classes form a deficiency-one net, completing uniquely. $\square$

The criterion is conditional; producing such locally coherent choices from bare partial-plane axioms is **not** established.