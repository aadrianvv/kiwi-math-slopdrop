# Large holes without general position by ordering the points

This is the proof of the [extension](nongeneric.md) checked in [Lean](../../../formalization/KiwiLean/R052.lean). It includes the plane directly. The argument uses the [deletion estimate](lean-proof.md#counting-deletions) and a second induction for linear growth.

**Theorem.** Fix $d\ge 2$ and $k,n,c$. Suppose a finite $P\subset\mathbb R^d$ is the union of $c$ classes, possibly overlapping. Within each class, the closed convex hull of any $d+1$ distinct points contains at most $k$ other points of that class. If $|P|$ is sufficiently large, $P$ has an $n$-hole.

First take one class. Write $q=d+1$ and $H(S)=P\cap\operatorname{conv} S$ throughout. Order $P$ by a linear functional taking distinct values on it. Points of $H(S)$ lie between the first and last members of $S$. Also, a vertex $x$ of $\operatorname{conv} S$ cannot belong to $H(H(S)\setminus\{x\})$, since any convex combination giving an extreme point can only give positive weight to that point.

## Two outcomes of Ramsey extraction

Suppose every nonempty $S\subseteq X\subseteq P$ satisfies $|H(S)|\le C|S|^{r+1}$. Fix target sizes $m,t$. From a sufficiently large $X$ we will obtain a hole of size $n$ or one of the following.

1. An $m$-set $Y\subseteq P$ with $|H(S)|\le q^2 C(2q)^r |S|^r$ for all nonempty $S\subseteq Y$.
2. Sets $E,W\subseteq X$ with $|E|\le 2q$ and $|W|=t$. The points of $W$ are vertices of $\operatorname{conv}(E\cup W)$, every $q$-subset of $W$ contains an extra point in its hull, and
   $$
   H(S)\subseteq\bigcup_{x\in S}H(E\cup\{x\})\qquad(S\subseteq W).
   $$

By finite Ramsey, pass to a large $U\subseteq X$ where $|H(S)|$ depends only on $|S|$ up to size $\ell=q+qm+2q+t+1$. The counts are bounded by $C\ell^{r+1}$, so we can take $|U|$ larger than this bound and larger than $q,n$.

Every subset of $U$ of size at most $\ell$ is in convex position. Otherwise some deletion from an $s$-set leaves the hull unchanged, so the uniform counts at sizes $s$ and $s-1$ agree. Fix the remaining $s-1$ points. Adding any point of $U$ leaves the hull unchanged, placing all of $U$ in a hull too small to contain it. Also, if any $q$-set has no extra point, all $q$-sets in $U$ have none. By Carathéodory, any extra point in the hull of any subset has a support of size at most $q$, which we can pad to size $q$ in $U$ avoiding that point. Hence in this case any $n$ points of $U$ work.

**First outcome.** Look for $F,A\subseteq U$, $|F|\le q$, and an $m$-set $Y\subseteq P$ with $H(Y)$ disjoint from $H(A)$, where each $y\in Y$ lies in $H(F\cup T_y)$ for some $T_y\subseteq A$ of size at most $q$. If found, take $B=\bigcup_{y\in S}T_y$ for nonempty $S\subseteq Y$. Then $|B|\le q|S|$ and $H(S)\subseteq H(F\cup B)\setminus H(B)$. Deleting $F$ costs at most $q^2C(q+q|S|)^r$ by the deletion estimate. This gives outcome 1.

**Second outcome.** Suppose no such $F,A,Y$ exist. Write $A<B$ if every member of $A$ precedes every member of $B$. For $A<B<\{z\}<F$ in $U$ with $|A|=|B|\le q$, $|F|\le q$, test whether
$$
H(A\cup F)\cap\{y:y\ge z\}=H(B\cup F)\cap\{y:y\ge z\}.
$$
By Ramsey we can make the answer depend only on the block sizes. Indeed color each ordered subset of size at most $3q+1$ by the finite table of tests for its possible decompositions. Do this also for the reverse order.

The answer must always be yes. For each choice of sizes take $2^m+1$ successive candidate blocks to the left of the same $z,F$. Put $A_0$ equal to their union. The points at or above $z$ occurring in the tested hulls number at most $m$, since $m$ such points would give the first outcome with $A_0$ and $F$. Their entire hull lies above $A_0$. Thus at most $2^m$ different intersections occur. Two blocks agree, proving the assertion by homogeneity. The reversed test works identically.

Reserve $q$ points at each end of the thinned order as $E$. Between them choose $t$ points $W$ with a spare separator between each two consecutive points. For $y\in H(S)$, $S\subseteq W$, take a support $T\subseteq S$ of size at most $q$. Let $x$ be the first member of $T$ above every separator strictly below $y$. Such a member exists since $\max T\ge y$.

If there are members of $T$ before $x$, some separator below $y$ separates all of them from $x$, by the choice of $x$. Replace this entire earlier block by as many left anchors. The first test preserves $y$. If there are members after $x$, a separator between $x$ and the next member is at or above $y$. Apply the reversed test to replace the later block by right anchors. Thus $y\in H(E\cup\{x\})$, giving outcome 2. All sizes needed for these extractions depend only on the fixed parameters.

## Lowering the slope

First prove the assertion for a bound $|H(S)|\le a|S|+b$ on nonempty subsets, by induction on the nonnegative integer $a$, allowing any $b$. At slope zero, $|X|\le b$. Otherwise apply the extraction with $C=a+b$, $r=0$ and $m=q^2 C+1$. Outcome 1 is impossible since $Y\subseteq H(Y)$.

In outcome 2 choose $t=qu$. Divide $W$ into $u$ consecutive groups of size $q$ and take one extra point from each group’s hull. Their order intervals are disjoint, and the vertex property excludes all of $W$. Write $Y$ for the resulting $u$ points. For each nonempty $S\subseteq Y$ choose one witnessing vertex for each of its members, collecting a set $B\subseteq W$ with $|B|\le |S|$. Then $H(S)\subseteq H(E\cup B)$ and $H(S)$ misses $B$ by extremality. Consequently
$$
|H(S)|\le a(2q+|B|)+b-|B|\le (a-1)|S|+2qa+b.
$$
Choose $u$ to be the threshold for this smaller slope. The induction hypothesis applies in the same ambient set $P$.

Now induct on the polynomial exponent. A constant bound again bounds $|X|$. In outcome 1 take $m$ to be the threshold for the lower exponent. In outcome 2 the union bound gives $|H(S)|\le C(2q+1)^{r+1}|S|$ on $W$, so take $t$ to be the threshold from the slope argument. Finally $X=P$ has the initial bound $(q+k)|S|^q$ by Carathéodory and padding, as in the [general-position proof](lean-proof.md).

## Several classes

Induct on the number of classes. Zero classes have empty union. Let $u$ be a positive threshold for $c-1$ classes and take an $nu$-hole $Z$ relative to a largest class, possible by the one-class theorem. If fewer than $u$ extra points of $P$ lie in its hull, one of $u$ consecutive groups of $n$ vertices has no extra point, since their hulls are disjoint. Otherwise restrict the other classes to $H(Z)\setminus Z$ and apply induction. Every point there belongs to a remaining class, and the cap survives restriction. The resulting hole is empty in $P$ because its hull stays inside $\operatorname{conv} Z$ and cannot contain any vertex of $Z$. $\square$
