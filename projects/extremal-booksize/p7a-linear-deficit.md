# The Erdős–Rothschild book problem at a linear edge deficit

Let $\gamma(n,c)$ be the minimum booksize (maximum edge codegree) among simple graphs on $n$ vertices with **every edge in a triangle** and more than $n^2/4-cn$ edges. We determine the function $\sigma(c)$ asked for in [Bollobás and Nikiforov, §4, pp. 7–8](https://arxiv.org/pdf/math/0405080#page=7), following [Erdős (1988), pp. 90–91](https://users.renyi.hu/~p_erdos/1988-27.pdf#page=10). Erdős credits the near-extremal square-array construction to a modification of an argument of Alon. We also obtain a second term, which can occur even when the leading coefficient stays constant.

For positive integers $r$ define
$$
     Q_r=\min_{j\ge1,\ j\in\mathbb Z}\max\{1/j,j/r\}.
$$
Equivalently, for $k\ge1$ it equals $1/k$ on $[k^2,k(k+1)]$ and $(k+1)/r$ on $[k(k+1),(k+1)^2]$, by comparing $j=k,k+1$. For fixed $c>0$ put
$$
       q=\min\left\{\frac13,\ \min_{r\ge1,\ r\in\mathbb Z}
                          \max\{Q_r,1/2-c/r\}\right\}.
$$
Only $r\le 6c$ can improve on or tie $1/3$, so this is a finite test with the baseline $1/3$ included. If $q=1/k$ for an integer $k\ge3$, put
$$
       L=\frac1k\sqrt{\left(c-k(k+1)(1/2-1/k)\right)_+}.
$$
Otherwise put $L=0$.

**Theorem.** For every fixed $c>0$,
$$
            \boxed{\displaystyle \gamma(n,c)=\frac{qn}{2}-L\sqrt n+O_c(1).}      \tag{1}
$$
In particular $\sigma(c)=\lim_n\gamma(n,c)/n=q/2$. For $0<c\le 2$ the answer is $n/6+O_c(1)$, and for $2<c\le13/6$ it is $n/6-\sqrt{(c-2)n}/3+O_c(1)$. The limiting ratio first drops below $1/6$ at $c>13/6$. The formula is unchanged if the edge condition uses a weak inequality.

For growing deficits we also prove
$$
         \gamma(n,f)\sim \frac{n}{2\sqrt{2f}}
         \qquad(f\to\infty,\ f=o(n^{2/3})).                          \tag{2}
$$

Both (1) and (2) are [proved in Lean](../../formalization/KiwiLean/P7a.lean). The [finite version of §3](supporting/deficit/lean.md) gives a single counting argument for the reciprocal and nonreciprocal cases.

## 1. Constructions

For the baseline $n/6+O(1)$ use twelve independent cells of sizes $n/12+O(1)$ in a $3\times4$ array with edges between different rows and different columns. Every edge has two common neighbor cells. The edge count is $n^2/4+O(1)$ since the base graph is regular.

For each eligible $r$, take a complete bipartite graph on parts $A,B$ with $|A|+|B|=n-r$ and add $r$ independent vertices. A new vertex sees a subset of each part, covering their Cartesian product. We need these rectangles to cover $A\times B$ and to have both sides nonempty. Every old edge is then in one to $r$ triangles, and each new edge has codegree equal to the opposite rectangle side size.

First balance $A,B$ to within one. We can cover with both side sizes at most $Q_r n/2+O_r(1)$. For $k^2\le r\le k(k+1)$ split each part into $k$ nearly equal groups and take all $k^2$ products, repeating as necessary. For $k(k+1)<r<(k+1)^2$ put $j=k+1$. Split each part into $r$ nearly equal groups indexed by $\mathbb Z/r\mathbb Z$. Give the groups in $A$ the $r$ translates of $\{0,1,\ldots,j-1\}$ as lists of new neighbors, and the groups in $B$ the translates of $\{0,j,\ldots,(j-1)j\}$. The latter set has size $j$ and all cyclic gaps at most $j$ since $(j-1)j<r<j^2$. Thus every two opposite lists meet. Each new vertex belongs to exactly $j$ lists on each side.

If $q=\max\{Q_r,1/2-c/r\}$, enlarge both sides of each rectangle to $\lceil qn/2\rceil+C_r$ with a sufficiently large fixed integer $C_r$. The edge count is then
$$
        \left\lfloor(n-r)^2/4\right\rfloor+2r(\lceil qn/2\rceil+C_r)
                     > n^2/4-cn,
$$
giving the desired bound when $L=0$.

When $L>0$, set $r=k(k+1)$ and $a=c-r(1/2-1/k)>0$. Take
$$
     |A|=(n-r)/2+\Delta,\qquad |B|=(n-r)/2-\Delta,
     \qquad\Delta=\sqrt{an}-C+O(1),
$$
rounding to integer sizes. Split $A$ into $k+1$ and $B$ into $k$ nearly equal parts. Take all $r$ products and enlarge both sides to $\lceil |B|/k\rceil$, possible for large $n$. The booksize is $n/(2k)-\sqrt{an}/k+O_c(1)$ and the number of edges above the requirement is
$$
      an-\Delta^2-2r\Delta/k+O_c(1)>0
$$
for a sufficiently large fixed $C$. This proves the upper bound in (1).

## 2. A bipartite core

Write $b$ for the booksize, $m$ for the edge count and $T$ for the number of triangles. We use the elementary inequality
$$
       (6b-n)T\ge b\left(\sum_v d(v)^2-nm\right).                    \tag{3}
$$
Indeed on an edge $xy$ with codegree $p$ there are $p+n-d(x)-d(y)$ common nonneighbors. Every vertex agrees in adjacency to some pair in each triangle. Summing the agreement counts weighted by $p$ over edges gives at least $nT$, and replacing the weight by $b$ gives (3) after using $\sum p=3T$.

Suppose $m\ge n^2/4-fn$, $f=o(n)$, $b<n/6$ and $f=o(n-6b)$. These assumptions cover the sequences used below. Since $b>0$, (3) gives
$$
    \sum_v(d(v)-n/2)^2\le n(n^2/4-m)\le fn^2,
    \qquad (n-6b)T\le bfn^2 .
$$
Thus $T=o(n^3)$, $m=(1/4+o(1))n^2$ and all but $o(n)$ degrees are $n/2+o(n)$. Some vertex with such degree lies in $o(n^2)$ triangles. Its neighborhood induces $o(n^2)$ edges and sends $n^2/4+o(n^2)$ edges to the rest by summing degrees. This gives a bipartition into sets of size $n/2+o(n)$ with $o(n^2)$ missing crossing edges. On either side all but $o(n)$ vertices see all but $o(n)$ of the opposite side. Call these vertices typical.

If a vertex of degree at least $0.4n$ has typical neighbors on both sides, its neighbors on each side number at most $b+o(n)$, impossible. Hence each such vertex has at least $0.4n-o(n)$ typical neighbors on just one side. Two using the same side cannot be adjacent since they share at least $0.3n-o(n)$ neighbors. We have therefore partitioned all these high-degree vertices into independent sets $A,B$. The remaining $s=O(f)$ vertices form $S$, by the degree variance bound. Put
$$
     |A|=(n-s)/2+\Delta,\quad |B|=(n-s)/2-\Delta,\quad\Delta\ge0,
     \qquad M=|A||B|-e(A,B).
$$
Counting edges incident to $S$ gives
$$
      M+\Delta^2+\sum_{v\in S}(n/2-d(v))\le fn+s^2/4 .                \tag{4}
$$
In particular $M=O(fn)$ and $\Delta=O(\sqrt{fn})$.

For $v\in S$ denote its two neighborhoods in $A,B$ by $A_v,B_v$. The rectangles $A_v\times B_v$ cover every present edge between the two parts. Moreover if $|B_v|>b+t$, every $x\in A_v$ misses at least $t$ vertices in $B$ by the book bound on $xv$. Thus
$$
                |A_v|\le M/t \qquad(t>0,\ |B_v|>b+t),                \tag{5}
$$
and similarly in reverse.

## 3. Fixed deficits

Assume to the contrary that the lower estimate of (1) fails by an unbounded amount. Pass to a sequence with
$$
          h=qn/2-b,\qquad h-L\sqrt n\longrightarrow+\infty .
$$
Apply §2 with $f=c$. Pass to subsequences so $s$ is fixed, $2b/n\to p\le q$, and all the individual side sizes $|A_v|,|B_v|$ divided by $n$ converge. Some rectangle has both sides of linear size since $M=O(n)$ and $s$ is bounded. By (5) such a rectangle has each side at most $b+O(1)$, so $p>0$.

Keep those $r$ rectangles for which both limiting side fractions are at most $p/2$. Every discarded rectangle has one side $O(1)$ by (5), and accounts for $O(n)$ pairs. The retained rectangles thus cover the product up to $O(n)$ pairs, and $r\ge1$. Each corresponding vertex has degree at most $2b+O(1)$. Indeed this follows from (5) when both sides have linear size, and otherwise its degree is at most $pn/2+o(n)$. Hence (4) gives
$$
           M+\Delta^2\le [c-r(1/2-q)]n-2rh+O(1).                   \tag{6}
$$
In particular $c>r(1/2-q)$, since $h\to\infty$.

Put $j=\lceil 1/p\rceil$. All but $O(1)$ vertices on either side belong to at least $j$ retained rectangles, since $j-1$ opposite sides cover at most $(j-1)pn/2+o(n)$ vertices, leaving a linear deficit. Summing memberships gives $rp\ge j$. Therefore $Q_r\le p$ and the definition of $q$ together with the strict budget inequality gives
$$
                          p=Q_r=q.                                \tag{7}
$$
If $q$ is not the reciprocal of an integer, $rq=j$. Equality in the limiting membership counts forces all $r$ retained rectangles to have both sides of size $qn/2+o(n)$. Thus each side is at most $b+O(1)$ by (5). Counting memberships in $A$ gives $r(b+O(1))\ge j|A|-O(1)\ge jn/2-O(1)$, contradicting $h\to\infty$.

### The reciprocal case

Write $q=1/k$, so $k^2\le r\le k(k+1)$ by (7). We use the following observation on either part, say $A$. If $|B|-kb\to\infty$, all but $o(n)$ vertices in $A$ belong to at least $k+1$ retained rectangles. Indeed put $t=(|B|-kb)/(2k)$. Rectangles having $|B_v|>b+t$ meet only $O(n/t)=o(n)$ vertices of $A$ in total, by (5). Every remaining vertex with at most $k$ memberships leaves at least $kt$ pairs uncovered by retained rectangles, and there are only $O(n)$ such uncovered pairs.

Since $|A|-kb=kh+\Delta-s/2\to\infty$, applying this observation to $B$ gives $rq\ge k+1$, hence $r=k(k+1)$. Set $a=c-r(1/2-q)>0$. Now $kL=\sqrt a$ and (6) gives $\Delta\le\sqrt{an}+O(1)$, so $|B|-kb\to\infty$ as well by the assumed divergence of $h-L\sqrt n$. The membership count holds in both directions. Since $rq=k+1$, once more all retained sides have linear size and are at most $b+O(1)$ by (5).

Count vertices in $A$ having at most $k$ memberships. There are at least
$$
     |A|-r(b+O(1))/(k+1)=\Delta+kh-O(1)
$$
of them, and each leaves at least $kh-\Delta-O(1)$ pairs uncovered. Each discarded rectangle has one side $O(1)$. Omit from $A$ the $O(1)$ vertices in such small $A$-sides. For every other vertex the discarded rectangles add at most $O(1)$ opposite vertices. Thus actual missing pairs satisfy
$$
          M\ge(\Delta+kh-O(1))(kh-\Delta-O(1))
             \ge k^2h^2-\Delta^2-O(h).
$$
Combining with (6) gives $h\le\sqrt{an}/k+O(1)$, the last contradiction. The subsequence argument proves the $O_c(1)$ bound for each fixed $c$.

## 4. Growing deficits

For $f\to\infty$ and $f=o(n^{2/3})$ set $k=\lfloor\sqrt{2f}\rfloor$, $r=k^2$. The construction with $k$ groups on each side has at least $\lfloor(n-r)^2/4\rfloor+k(n-r)>n^2/4-fn$ edges and booksize at most $\max\{1,\lceil(n-r)/(2k)\rceil\}$ since each old edge belongs to exactly one rectangle. This proves the upper bound in (2).

For the lower bound assume $b\le n/\sqrt f$, so §2 applies. Choose $t$ with $f=o(t)$ and $t=o(n/\sqrt f)$, possible by the assumption on $f$. Remove from consideration all vertices in $A,B$ missing more than $t$ opposite vertices. There are $O(fn/t)=o(n)$ such vertices. The remaining present crossing edges number $(1+o(1))n^2/4$. Each is covered by a rectangle meeting both remaining sides. For each of these $r'$ useful rectangles, **both original sides** have size at most $b+t$ by the book bound at a remaining neighbor on each side. Its vertex has degree at most $2(b+t)+s=o(n)$. Hence (4) gives $r'\le (2+o(1))f$ and
$$
                   (1+o(1))n^2/4\le r'(b+t)^2.
$$
This proves (2).

See the [source statements and earlier estimates](supporting/deficit/PRIOR.md).
