# Exact eventual maximizers and minimizers in the dense and complementary regimes

The exact upper problem for prescribed comparable pairs was posed by [Fishburn and Trotter (1992), pp.25–26](https://trotter.math.gatech.edu/papers/76.pdf). For the two extrema at fixed density see [McDiarmid, Penman and Iliopoulos (2016), §§1 and 7](https://arxiv.org/abs/1603.02901). We use the notation and previous results on [polynomial factors](../../p6b-relative-asymptotics.md), [the lattice profile](profile.md) and [reciprocal parameters](reciprocal.md).

Fix $0<p\le1/2$, set $k=\lceil1/p\rceil$, $m=\lceil(1-p)\binom n2\rceil$ and $m'=\binom n2-m$. We maximize the number of linear extensions among orders with $m$ comparable pairs and minimize it among those with $m'$ comparable pairs. Equivalently these are $f^+(n,1-p)$ and $f^-(n,p)$, since deleting a cover decreases the pair count by one and strictly increases the extension count, and any nontotal order can also gain one comparison. For the latter, choose a minimal $x$ among points having an incomparable point, then a maximal $y$ among those incomparable to $x$. Every strict predecessor of $x$ is below $y$ and every strict successor of $y$ is above $x$, so adding only $x<y$ preserves transitivity and strictly decreases the extension count.

**Proposed theorem.** For all sufficiently large $n$ depending on $p$, the following finite list contains precisely the candidates needed for both problems. Compare their exact values separately for the two respective objectives, retaining all maximizing and minimizing ties. It describes every optimizer up to isomorphism and duality.

Enumerate positive integer sizes $s_1\le\cdots\le s_k$ of sum $n$. Put
$$
 E=\sum_{i<j}s_i s_j,\qquad F=\prod_i s_i!.
$$

* If $h=m-E\ge0$, choose any part of size at least $h+1$, skipping infeasible choices. For the maximum, take successive antichain layers of the given sizes in any order and impose an inward or outward star of $h$ comparisons within the chosen part, leaving the other points there isolated internally. The value is $F/(h+1)$. For the minimum take disjoint chains of the given sizes and replace a consecutive block of $h+1$ points of the chosen chain by one point in parallel with a chain of length $h$. The value is $(h+1)n!/F$. For zero surplus make no changes.
* If $1\le d=E-m\le s_1$, take the same base layers or chains and use two parts of the smallest sizes $t=s_1$, $s=s_2$. For the maximum arrange those two layers consecutively, in either order. Omit the $d$ comparisons between one vertex of the size-$s$ layer and any $d$ vertices of the size-$t$ layer. For $d=1$ the choice of which endpoint to call the center is immaterial. The value is
$$
 F\left(1+\frac{d}{s(t-d+1)}\right).
$$
For the minimum, writing the chosen chains in increasing order as $x_1,\ldots,x_s$ and $y_1,\ldots,y_t$, impose $x_1<y_{t-d+1}$ and its transitive consequences, or use the dual. The value is
$$
 \frac{n!}{F}\left(1-\frac{\binom{s+d-1}{d-1}}{\binom{s+t}{s}}\right).
$$
* Skip other size lists.

In particular the exact counts require only polynomially many candidates for each fixed parameter. We make no claim of an effective threshold for $n$.

## Localization for both objectives

Write $G$ for the comparability graph in the upper problem and the incomparability graph in the lower. In either case it has $m$ edges. Write $V=e(P)/n!$ in the first case and $V=1/e(P)$ in the second. Both are bounded by the volume $|K(G)|$ of the clique-inequality body by the volume correspondence and polarity. Along any optimizing sequence the profile theorem for $k\ge3$ (or the reciprocal result at $p=1/k$) says that $V$ and $|K(G)|$ are asymptotic to the same optimum at the specified parameter.

We establish the following structural properties. In a partition into $k$ parts of the optimal limiting proportions, let $H$ count the edges within parts and $D$ count the missing cross edges. There is such a partition for which
$$
 H=O(1),\qquad D=o(n),\qquad HD=0.                                      \tag{1}
$$

At $p=1/k$, the ratio to $B_*(n,p_G)$ in the reciprocal proof tends to one since $p_G=p+(1-p)/n+O(n^{-2})$. Hence the one- and two-vertex deletion property holds by the proved upper bound. The fiber argument there gives independent parts with maximum missing cross degree $o(n)$. Their proportions $x_i$ have collision at most $p_G$. The factorial bound and the entropy expansion at the uniform vector force $n(p_G-\sum x_i^2)=o(1)$, since the variations are $O(n^{-1/2})$. This is $2D/n=o(1)$.

For the other parameters $1/k<p<1/(k-1)$ we have $k\ge3$. We give the equality details in the lattice proof. Start with its stability partition. Every vertex must be within $o(n)$ adjacency changes of some ideal type, uniformly. Suppose instead there is a vertex at distance at least $\epsilon n$ from every type. Apply the bounded loss reduction there with fixed $\delta<\epsilon$ as small as needed. This vertex is among the boundedly many removed. In the notation of that proof each removed vertex incurs in the exponent the term
$$
 L_u=\log(s_u/c_u)-(z_u-c_u)/a\le0,
$$
where $s_u$ is the total mass of parts with negligible adjacency, $z_u$ its limiting closed nondegree proportion, and $c_u=b$ if $s_u=b$ and $a$ otherwise. Here $a>b$ are the two masses. For our vertex this term is bounded away from zero negatively in terms only of $p,\epsilon$. Indeed either $s_u>c_u$ from a fixed finite set, or there is just one negligible part and $z_u\ge s_u+\epsilon$. The case $s_u=0$ is excluded there. Removing boundedly many vertices and reassigning $o(n)$ others has no effect on these limits.

For a positive limiting small-part offset $t_0$ the profile proof gives an upper ratio to $B(n,p_n)$ of at most $(1+O_p(\delta))\exp(-\gamma t_0+\sum L_u)$, whereas the constructed lower ratio is at least $\exp(-\gamma t_0)$ in the limit. Taking $\delta$ small enough contradicts optimality. For zero offset its collision constraint (4) forces $z_u=c_u$ throughout, also impossible. This proves the claimed uniform edit bound. Reassign each vertex to its unique ideal type. Only $o(n)$ move. Hence both the maximum internal degree and the maximum missing cross degree are $o(n)$.

The number $H$ is bounded: if not, choose arbitrarily many fixed internal edges and apply the endpoint deletion estimate of the profile proof. More explicitly the estimate for any fixed $l\le H$ gives
$$
 |K(G)|\le (1+o(1))\frac{F}{n!(l+1)},                              \tag{2}
$$
by deleting their endpoints, applying the pair bound to them in their own part scales, and ignoring all remaining internal edges on the base. Here $F$ refers to the reassigned parts. To justify a priori that $F/n!$ is within a bounded factor of $B(n,p_n)$, the internal matching bound in the profile proof gives a bounded vertex cover of all internal edges. As the maximum internal degree is $o(n)$ we have $H=o(n)$. Consequently $\sum x_i^2\le p_n+o(1/n)$, so the bound follows from the minimum entropy formula and Stirling. Since $V/B(n,p_n)$ stays bounded below positively, (2) forces $H=O(1)$.

Now write $j$ for the small size, $a_n,b_n$ for the optimal masses at $p_n=p+(1-p)/n$, $u=j-nb_n$, and $w_i=s_i-na_n$ over the large parts. Counting all edges gives
$$
 \frac{u^2+\sum_i w_i^2}{2n}
 =(a_n-b_n)u-D/n+O(1/n).
$$
As in the profile proof the factorial expansion first gives $u=O(1)$, then
$$
 \log\frac{F/n!}{B(n,p_n)}
 =-\gamma u-\frac{D}{an}+o(1).
$$
Pass to a further subsequence where $u\to t_0\ge0$ and $H$ is constant. For $t_0>0$ the constructed lower ratio is at least $e^{-\gamma t_0}$, so (2) with $l=H$ forces $H=0$ and $D=o(n)$. For $t_0=0$ the collision identity gives $D=o(n)$. Balancing the large parts at fixed $j$ maximizes $E$. Hence the least possible number $h_n(j)$ of required internal edges there satisfies $h_n(j)\le\max(0,H-D)$. The profile construction has limiting ratio at least $1/(1+h_n(j))$ along a further subsequence with this bounded integer constant. Thus (2) forces $H=h_n(j)$, and if $H>0$ then $D=0$. This proves (1).

## Internal edges only

Suppose $D=0$. The parts are fully joined in $G$. In the upper problem this is an ordinal sum of the induced part orders, since each part is connected in its incomparability graph (its size tends to infinity and $H$ is bounded). Indeed every point outside a part has the same orientation towards any two incomparable points of that part, by transitivity. For the lower problem there are no comparisons between parts. In the upper problem the internal factors are bounded by the star theorem, giving $e(P)\le F/(H+1)$, attained by the listed example. Equality for $H>0$ requires all edges in one part and the star form by Fishburn and Trotter, Theorem 2.

For the lower problem each part with $l$ internal incomparabilities has at least $l+1$ extensions. Indeed its reciprocal count is bounded by the clique volume of the incomparability graph, at most $1/(l+1)$ by the pair lemma. Equality requires the incomparability graph to be a star with possible isolates. To see this, equality in the pair proof requires $d_i+d_j=l+1$ on every edge, hence all pairs of edges meet. This leaves only a star or triangle, and a triangle has clique volume $1/6<1/4$. Thus equality globally requires a single star in one part, or no edges. Removing the root leaves a chain, and the points incomparable to the root are consecutive in it, precisely the indicated pattern.

## Missing edges only, upper count

Suppose $H=0$ and $D=d>0$. In the upper case the parts are antichains. Their cross comparisons have a consistent direction for each pair of parts. Indeed each vertex has all neighbors in any given other part on just one side, and two vertices in a part have a common neighbor in the other, since $d=o(n)$. The directions totally order the parts by a choice of one mutually comparable representative in each. Nonconsecutive parts are fully comparable by transitivity through an intermediate part.

Fix independent uniform permutations inside the parts. The number of extensions divided by $F$ is the expected number of legal interleaving words of these permutations. The sorted word contributes one. Every other word has inversions using only the $d$ missing pairs. Count first words whose inversion graph is a star with $q$ edges. They arise by moving one point across $q$ points in a neighboring part. If the center is in a part of size $S$, the other part of size $T$, and the center is incident to $b$ omissions there, its contribution is
$$
 \frac{(b)_q}{S(T)_q}
$$
with falling factorials. Indeed it must be last or first in its own part, and the $q$ crossed points must be first or last in the other. When $q=1$ count each edge just once. The contribution for $q=1$ is at most $d/(st)$, with $s,t$ the second smallest and smallest part sizes. For $q\ge2$, any $q$ distinct omitted pairs can give at most one such star with a specified center. Also $S(T)_q\ge s(t)_q$ by the choice of sizes, since it is better to repeat the smaller size in the falling factorial. Thus the contribution is at most $(d)_q/[s(t)_q]$. These bounds hold simultaneously for the proposed single star. Their sum over $q\ge1$ is $d/[s(t-d+1)]$ by the hockey-stick identity.

For clarity, we bound all other interleavings. An inversion graph with no disjoint edges is a star since all edges run between consecutive parts, making the graph bipartite. A star cannot cross two different boundaries because that would reverse a pair from nonconsecutive parts. Write $M$ for the number of unordered pairs of disjoint omitted edges. The $q=2$ star bound loses at least $2M/[st(t-1)]$ relative to the single-star construction. All nonstar inversion graphs together contribute only $O_p(M/n^4)$. Here are details. Specify the number $v\ge4$ of vertices touched by inversions. In each part the touched points form a prefix and suffix of its fixed permutation, since a point crossing a boundary forces all points of that part nearer that boundary to cross too. There are at most $2d$ touched points, so these two segments are disjoint for large $n$. The choices of their lengths and the subword of touched part indices determine the whole word: every untouched point has no inversions, so its relative order with all points is fixed. There are at most $(v+1)^{2k}k^v$ such descriptions. For a fixed word, choose four touched positions witnessing two disjoint inversions in at most $v^4$ ways, assign their identities in at most $8M$ ways, and assign each remaining touched position one of the at most $2d$ endpoints. Each full assignment of distinct identities has probability at most $(C_p/n)^v$ since $v\le2d=o(n)$. Sum over $v$ to obtain the stated bound. When $M>0$ this is strictly less than the loss at $q=2$. If $M=0$ the omitted pairs form a star. For $d\ge2$ equality at $q=2$ requires all omissions across one boundary, using the two smallest sizes with the center in the larger. For $d=1$ equality at $q=1$ requires just the two smallest sizes. This proves the upper classification.

## Missing edges only, lower count

In the lower case the parts are chains. A cross comparison $x_i<y_{t-j+1}$ from a chain of size $s$ into one of size $t$ consumes a rectangle of $ij$ cross comparisons by transitivity. We use $s,t$ locally for this ordered pair. For a uniform interleaving of all the chains, its two-chain restriction is uniform. Failure of this comparison means $y_{t-j+1}$ precedes $x_i$. The number of violating two-chain words is at most
$$
 \binom{s+t}{i-1}\binom{s+t}{j-1},
$$
because fixing the slots of the first $i-1$ letters of the first chain and the last $j-1$ of the second forces the rest in sorted order. If $i=1$ and $j=d$ the exact probability is
$$
 R(s,t)=\binom{s+d-1}{d-1}/\binom{s+t}{s}.
$$
For $j=1$ and $i=d$ use the dual formula. These comparisons consume the entire budget. For $s\ge t$ the larger violation probability is $R(s,t)$. This is strictly decreasing in each size when $d\le\min(s,t)$, by the binomial ratios. Hence the best such pair uses the two smallest sizes.

If neither type occurs, all failures together have probability negligible compared with this best one. For each fixed pair of chains put $S=\max(s,t)$ and use $R(S,\min(s,t))$ for comparison. When $i=1$ or $j=1$ the smaller lengths $1,\ldots,d-1$ contribute only $O_p(d/n)$ times this reference by the successive binomial ratios. When $i,j\ge2$ with $ij\le d$ we have $d\ge4$ and $i+j-2\le d/2$. Relative to the reference, the displayed word bound gives at most
$$
 \frac{(s+t)^{i+j-2}(d-1)!}{S^{d-1}(i-1)!(j-1)!}
 \le 4^d(d/S)^{d-1-(i+j-2)}.
$$
Indeed split the factorial ratio at $(i+j-2)!$. The sum over at most $d^2$ choices tends to zero, since $d=o(n)$ and the exponent is at least $d/2-1$. There are only boundedly many chain pairs and orientations. Thus a minimizing order must attain the listed single-comparison closure. This completes the proof. $\square$
