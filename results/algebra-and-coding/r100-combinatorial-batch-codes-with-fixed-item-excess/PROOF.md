# Combinatorial batch codes with a fixed excess of items

Write $N(n,k,m)$ for the minimum total copies when storing $n$ distinct items on $m$ servers so any $k$ distinct items may be retrieved, at most one per server. The case $n=m+2$ was treated by [Brualdi, Kiernan, Meyer and Schroeder](https://doi.org/10.3934/amc.2010.4.419) and [Bujtás and Tuza](https://doi.org/10.18514/mmn.2011.325). [The 2018 account](https://doi.org/10.3934/amc.2018040) describes the gap beginning at $m+3$ and gives selected small-parameter results. This is part of [the 2008 question on lower item counts, §5](https://arxiv.org/abs/0809.3357).

Fix an integer $s\ge3$. Let $k\to\infty$, $m-k\to\infty$, and put
$$
      u=\min\{m-k,\sqrt{(s-1)k}\},\qquad H=k/u.
$$
Then
$$
 N(m+s,k,m)=m+k+u+(s-1)H+
              O_s(H^{1-1/(s-1)}+H/u).
$$
In particular for $m-k\ge\sqrt{(s-1)k}$ the excess over $m+k$ is asymptotic to $2\sqrt{(s-1)k}$. For $s=3$ we improve the error above to $O(1+H/u)$, in particular $O(1)$ in this last regime.

## Lower bound

Represent each server by its set of stored items. Hall's condition is equivalent to
$$
 e(A)\le |A|-s \quad\text{whenever }|A|\ge n-k,
$$
where $e(A)$ counts servers whose whole set lies in $A$, including multiplicities. Indeed take complements of the requested sets.

If there is an empty server, move one copy from a server containing at least two items to this server. Such a source exists since there are more items than servers, and no neighborhood shrinks in size. If there is a singleton server, delete it and its item, removing all copies of that item. The remaining items retain their Hall condition. Repeat until each server stores at least two items. The number of servers cannot drop below $k$, since the number of items continues to exceed it by $s$. Write $k+j$ for the final server count, $t=j+s$, $v=k+t$ for the number of remaining items. Each deletion saved at least one copy.

Let $F$ be the multigraph of two-item servers on these $v$ items, including isolated vertices. Let $h$ count tree components. The union of the nontree components and any at most $s-1$ tree components has $e(A)\ge |A|-(s-1)$, so has size at most $t-1$. In particular $h\ge s$, and averaging over $s-1$ trees gives
$$
 h\ge (s-1)v/(t-1).
$$
For the storage bound choose a spanning forest of $F$. If $z$ is the total number of components, the forest has $v-z$ edges. Write $b$ for the number of two-item servers outside this forest. Thus $b$ is at least the number of nontree components, but may be larger. The number of servers with at least three items is $z-s-b$. To handle possible excess cycles, let $E$ be the sum of edges minus vertices over nontree components, so $z-b=h-E$. If $E>0$, the same union argument allows up to $s-1+E$ tree components, and gives $h\ge(s-1+E)v/(t-1)$. Consequently $h-E\ge(s-1)v/(t-1)$ in all cases. The final storage is at least $2(k+j)+h-E-s$. Restoring deleted copies gives
$$
 N\ge m+k+j+\frac{(s-1)k}{j+s-1}-s .
$$
Minimizing over $0\le j\le m-k$ proves the required lower bound with error $O_s(1+H/u)$ by minimizing $x+(s-1)k/x$ at $x=\min\{m-k+s-1,\sqrt{(s-1)k}\}$.

## Upper bound

Take $j=\lfloor u\rfloor$, $t=j+s$, $v=k+t$ and use $k+j$ servers for these items. All $m-k-j$ remaining servers are private singletons for additional items. It suffices to realize the Hall condition on the $v$-item system. Set
$$
 w=\lfloor(t-1)/(s-1)\rfloor,\qquad M=\lceil v/w\rceil.
$$
Take a simple graph with at least $M$ edges on $z=O_s(M^{1-1/(s-1)})$ points, $z\ge s$, with no cycle of length below $s$. For completeness choose a random graph on $z$ points with independent edge probability $c z^{-1+1/(s-2)}$. Expected edges are asymptotic to $(c/2)z^{1+1/(s-2)}$ and the expected number of cycles of lengths from three to $s-1$ is at most $\sum_{l=3}^{s-1} c^l z^{l/(s-2)}$. Choose small fixed $c$, take $z$ a sufficiently large constant times $M^{1-1/(s-1)}$ rounded up, and delete an edge per short cycle.

Make the $z$ points individual items. Select $s$ of them. For each of the other points use one server holding it together with those $s$ selected items. Partition the $v-z$ items left over into $p=\lceil(v-z)/w\rceil\le M$ groups of size at most $w$. In each group put one server on each edge of a spanning tree. For each group take one additional server holding a distinguished member together with the endpoints of its own distinct edge of the graph. Altogether this uses $(z-s)+(v-z-p)+p=k+j$ servers.

If a set $A$ meets a group partially, completing that group adds at least as many internal tree edges as added points, since the partial induced forest has at most its number of vertices minus one edges. Thus any Hall violation persists on completing each nonempty group. For a union of whole groups and $i$ individual points, the difference $|A|-e(A)$ is the deficiency on the individual points plus the number of groups included whose assigned edge is not entirely among these points. For $i\ge s$ the first term is at least $s$ by construction. For $i=0$ a violation would contain at most $s-1$ groups, giving size at most $(s-1)w<t$. For $1\le i<s$ the deficiency on these points equals $i$ and they span at most $i-1$ graph edges by the cycle restriction. A violation therefore contains at most $(i-1)+(s-1-i)=s-2$ groups. Its size would be at most $i+(s-2)w<t$ since $w\ge s-1$ eventually. This proves feasibility.

The total copies used are
$$
 m+k+j+p+(s-1)(z-s).
$$
Since $p=(s-1)H+O_s(1+H/u+z)$ this proves the estimate.

## Two anchor items for three extra items

For $s=3$ use only two individual items. Take $w=\lfloor(t-2)/2\rfloor$ and $p=\lceil(v-2)/w\rceil$ nonempty groups of the other items, each of size at most $w$. Put server trees on them as above. Arrange the groups along a path. For each consecutive pair place one server holding a designated member of each of the two groups together with one individual item, alternating the individual items along the path. This uses $v-2-p+p-1=v-3$ servers.

As before it suffices to test unions of whole groups and individual items. If neither individual item is included, a violation has at most two groups and size at most $2w<t$. With one individual item the active pairs are a matching, so $l$ included groups give deficiency at least $1+\lceil l/2\rceil$. A violation requires $l\le2$, so has size at most $1+2w<t$. With both individual items and a nonempty collection of groups the active graph is a forest, giving deficiency at least three. Total storage is $m+k+j+p-1$, proving the improvement. $\square$

For sufficiently large $k$ with $m-k\ge\sqrt{2k}$ the [exact result](exact.md) gives $N(m+3,k,m)=m+k+\lceil2\sqrt{2(k-1)}\rceil$. See also [prior bounds, checks and limitations](PRIOR.md).

For $s\ge4$, set $R=\sqrt{(s-1)k}$ and suppose $m-k\ge R$. The [weighted graph reduction](four.md) gives the next term beyond $m+k+2R$. For $s=4,5$ the [bounded-error result](sharp.md) yields
$$
 N(m+s,k,m)=m+k+2R+\lambda_s\sqrt R+O(1),
 \qquad \lambda_4=4/3,\quad\lambda_5=2.
$$
The [graph bounds](orders.md) give the order of the next term also for $6\le s\le11$ and $15\le s\le17$.
