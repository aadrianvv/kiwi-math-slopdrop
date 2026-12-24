# Three extra items, an exact formula

Use the notation of [the fixed-excess proof](PROOF.md). For all sufficiently large $k$ and $m-k\ge\sqrt{2k}$,
$$
 \boxed{N(m+3,k,m)=m+k+\lceil2\sqrt{2(k-1)}\rceil.}
$$

## Construction

Set $x=\lceil\sqrt{2(k-1)}\rceil$, $j=x-1$, $t=j+3$, $Q=x/2$, and $v=k+t$. Use $m-k-j$ private servers as before. On the remaining $v$ items take two individual anchors and
$$
     p=2+\lceil (k-1)/Q\rceil
$$
nonempty groups. One special group has capacity $\lfloor Q\rfloor+1$. The other $p-1$ groups form a path, with capacities alternating $\lceil Q\rceil,\lfloor Q\rfloor$, starting at the larger. Thus total capacity including the anchors is $3+\lfloor pQ\rfloor\ge v$. Use any sizes up to these capacities that fill $v$.

Use tree servers inside each group. Place one triple server on each path edge, using one item from each incident group and alternating the anchor used. Place one triple server on the special group (one item) and both anchors. The number of servers is $v-2-p+p-1=v-3$.

Test Hall on whole groups as in the main proof. With no anchors a violation would contain at most two groups of combined size at most $2Q+1<t$. With one anchor the active graph is a matching, so a violation can use at most two groups, which if both present must be matched. Their sizes sum to at most $2Q$, so with the anchor this still falls short of $t$. With both anchors and any path group present the deficiency is at least three, and both anchors with just the special group comprise fewer than $t$ items for large $k$.

The total copies used are
$$
 m+k+j+p-1=m+k+x+\lceil 2(k-1)/x\rceil.
$$
This achieves the formula. Indeed for any positive integer $b$ the minimum of $x+\lceil b/x\rceil$ over positive integers occurs at $x=\lceil\sqrt b\rceil$ and equals $\lceil2\sqrt b\rceil$. With $a=x-1$, split the range $a^2<b\le(a+1)^2$ at $a(a+1)$ to verify it.

## Structure of any improvement

Suppose along a sequence with $k\to\infty$ fewer copies suffice. Remove singletons and use the notation of the lower bound in the main proof, now with $s=3$. In particular $h$ counts tree components of the two-item servers, $E$ the excess on nontree components, and $j$ the remaining number of servers minus $k$. Again put $t=j+3$, $v=k+t$, $x=j+1$, $Q=x/2$. Let $B$ be the sum of server sizes minus three over servers of size at least three. Total storage is at least
$$
 m+k+j+h-E-3+B,\qquad h-E\ge (2+E)k/(j+2).
$$
Consequently $E=0$ eventually by the arithmetic-geometric mean inequality. The same bound forces $j\sim\sqrt{2k}$ and $h\sim\sqrt{2k}\sim 2Q$. Set $p=h-2$. Comparing our supposed improvement to $m+k+x+\lceil2(k-1)/x\rceil$ gives
$$
                  v>3+(p+B)Q.                                        \tag{1}
$$

Contract the $h$ trees, counting an isolated item as a tree. Call their sizes $w_i$. Always include the union of the nontree components, of size $z$, in a Hall test. Thus for a set $U$ of tree indices the number $e_*(U)$ of larger servers whose tree indices all lie in $U$ satisfies
$$
 z+\sum_{i\in U}w_i\ge t \quad\Longrightarrow\quad e_*(U)\le |U|-3.    \tag{2}
$$
This holds because the included two-item servers have deficiency exactly $|U|$. In particular every pair satisfies $w_i+w_j+z\le2Q+1$. Averaging over all pairs and using (1) shows $z=O(1)$, since $2(v-z)/h+z\le2Q+1$ and $h\sim2Q$. Averaging over partners of a largest tree also gives $\max w_i\le Q+O(1)$ using $(v-z)/h\ge Q-O(1)$.

Write $\delta_i=Q-w_i$. Then
$$
          \sum_i\delta_i<(2-B)Q+z-3 .                              \tag{3}
$$
All but at most one $\delta_i$ are at least $-1/2$ by the pair constraint, and the remaining one is bounded below. Hence $B=O(1)$ and the sum of positive deficits is $O(Q)$. All but $O(1)$ of the $h-3$ larger servers are therefore triples.

## Forcing the two anchors

Call a tree heavy if $w_i\ge Q-Q^{2/3}$ and light otherwise. There are $O(Q^{1/3})$ light trees. Three heavy trees always have total size above $t$ for large orders. By (2) no triple server can use only heavy tree indices (even with repetitions or using items from nontree components), since we could place those indices in a set of three heavy trees.

There are only $O(Q^{2/3})$ triples using at most one distinct heavy tree. Indeed fix a set of at most two light indices. Among triples whose light indices lie in this set and which meet exactly one heavy tree, at most two distinct heavy trees can occur. Otherwise the two light and three heavy indices would support three triples, violating (2). The number of such triples is at most two by padding the heavy indices to three and applying (2) again. Triples involving light trees but no heavy one are also negligible. All such triples together are at most the number of light trees by adding any three heavy trees in (2).

The remaining $(1-o(1))h$ triples each use two distinct heavy trees and a light tree of size at most $1+2Q^{2/3}$ by (2). Call such a small tree an anchor. For each fixed anchor the heavy pairs on its triples form a matching. Two intersecting pairs, including repeated pairs, would give two triples on that anchor and at most three heavy indices, contradicting (2) after padding to three heavy indices. On any such pair we have
$$
                 \delta_i+\delta_j\ge w_{\rm anchor}+z-1\ge0.        \tag{4}
$$
At least two anchors are needed. There are at most three by (3), since each contributes $Q-o(Q)$ while all negative deficits together cost at most $h/2+O(1)\sim Q$. If there are three, some matching has size at least $(1-o(1))h/3$. Its total deficit is nonnegative, so the sum of all deficits is at least $3Q-h/6-o(Q)>2Q+O(1)$, a contradiction. Thus there are exactly two. Each matching covers all but $o(h)$ trees. By (3) and (4) this forces $B=0$ and all nonanchor tree sizes to be $Q+o(Q)$ uniformly. Indeed a light nonanchor with deficit bounded below by a positive fraction of $Q$ would be uncovered by both matchings and contribute that extra amount, while uncovered negative deficits cost only $o(Q)$.

Now call all nonanchors bulk trees. The same matching and triple arguments apply with these as the heavy trees because any three still exceed $t$. With just two other trees, at most two triples involve fewer than two bulk trees. In detail the single-bulk triples use at most two distinct bulk indices as above, and all triples with at most one bulk index together are bounded by two by padding to three. Each anchor matching therefore misses only $O(1)$ bulk trees. If the two anchors have weights $a,b$, the sum of bulk deficits is less than $a+b+z-3=o(Q)$ by (3). By (4) and the bounded negative deficits this is impossible if either $a+z-1$ or $b+z-1$ is positive. Hence $a=b=1$ and $z=0$.

## The capacity of the remaining trees

There are $p=h-2$ bulk trees and $p-1$ triples. Each triple now yields either a pair of bulk indices or a single bulk index, since only two items are anchors. The pairs form a graph with possible parallel edges, of maximum degree two by the two matchings. Count the singletons as marks on their corresponding vertices. For any at least three vertices the number of induced edges plus marks is at most their number minus one by (2), using both anchors.

Each connected component of this graph has at least its order minus one edges plus marks. All components with at least as many edges plus marks as vertices together have at most two vertices, by the preceding constraint on their union. Their total number of edges plus marks is at most two by padding to three vertices. Thus all but at most two vertices form at most three unmarked tree components, since the total number of vertices minus edges and marks is one. In particular there is a component of size at least three. Combining it with any component having strictly more edges plus marks than vertices contradicts the same constraint. Hence there is exactly one unmarked tree component of positive deficiency, necessarily a path, and the remaining $l\le2$ vertices together have deficiency zero.

Along the path consecutive weights sum to at most $2Q$ by (4). In seeking a contradiction to (1), we can assume every bulk weight is at most $\lfloor Q\rfloor+1$. Otherwise the pair constraint forces every other weight to be at most $Q-1/2$, contradicting (1) since the largest weight is at most $Q+O(1)$. A path of length $p-l$ in vertices has total weight at most $\lceil(p-l)Q\rceil$. For even order pair successive vertices. For odd order at least three, the same pairing can leave either endpoint free. If $Q$ is integral and an endpoint exceeds $Q$, one must also exclude a path alternating $Q+1,Q-1,\ldots,Q+1$. This would violate the pair bound on the two endpoints. Thus one may leave an endpoint of weight at most $\lceil Q\rceil$ free.

If $l=0$ the capacity already suffices. If $l=1$, the extra vertex has weight at most $\lfloor Q\rfloor+1$. If $l=2$, those two vertices together with the anchors have deficiency two and so their combined weight excluding the anchors is at most $2Q-1$. In all cases the total bulk weight is at most $\lfloor pQ\rfloor+1$, by considering integral and half-integral $Q$. This contradicts (1) and proves the formula. $\square$
