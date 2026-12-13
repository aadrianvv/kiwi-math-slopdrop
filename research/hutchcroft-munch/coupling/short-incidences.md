# A bounded path condition for the incidence correction

This supplements the [incidence correction](../harnack/incidence.md) and [bounded-flow criterion](../bounded-flow.md). Assume the same standing hypotheses on a connected simple graph of maximum degree $D$ and nonnegative Ollivier–Ricci curvature for its half-lazy simple walk. A single vertex is trivial.

Fix a root $o$ and let $f=d_o$. Use arrows on graph edges to denote steps increasing $f$ by one. In a finite hereditary set $Y$, an incidence is a pair $(v,z)$ with $v\in Y$, $z\notin Y$, and $v\sim z$. Write $t_0(v,z)=f(z)-f(v)$, which is either zero or one by heredity. An incidence arrow
$$
 (v,z)\longrightarrow (w,z')
$$
requires $v\to w$ and a path of outward steps from $z$ to $z'$, allowing length zero. The length of that second path is $1+t_0(w,z')-t_0(v,z)\in\{0,1,2\}$.

**Proposition.** Suppose for every root and every finite hereditary $Y$ the directed paths of incidences which start with an initial bit one and end with an initial bit zero have length at most $K$. Then uniform volume doubling and pointwise diffusive displacement hold with constants depending only on $D,K$.

### A sorting rule

Form a list of all pairs of incidences $(a,b)$ such that $t_0(a)=1$, $t_0(b)=0$, and $b$ is accessible from $a$ by a directed path. Every such path has length $f(v_b)-f(v_a)$, where $v_a$ denotes the first vertex in $a$. Process the pairs in order of decreasing length. Accept a pair if both incidences are unused. Each accepted pair uses its two incidences permanently. Change the bit at the first to zero and at the second to one, and leave all other bits unchanged.

The resulting bits $t$ are nondecreasing along incidence arrows. Otherwise there is an arrow $u\to v$ with $t(u)=1$ and $t(v)=0$. Let $a=u$ if $u$ is unused, and otherwise let $a$ be its partner, so $(a,u)$ was accepted. Let $b=v$ if $v$ is unused, and otherwise let $b$ be its partner, so $(v,b)$ was accepted. Then $(a,b)$ was on the list. Its length exceeds the lengths of any of the stated accepted pairs. Both its endpoints would have been free when considered, which contradicts their eventual status.

For each matched pair route one unit along any witnessing incidence path. Let $m(x,y)$ be the sum of those units across $x\to y$ in $Y$, projected to the first coordinates. Conservation gives
$$
 \sum_{x\to y}m(x,y)-\sum_{u\to x}m(u,x)
 = \sum_{z\notin Y,\ z\sim x}\big(t_0(x,z)-t(x,z)\big).
$$
Any path crossing this edge starts at an incidence whose initial vertex is in $B(x,K)$. No initial incidence is used twice, so $0\le m(x,y)\le D|B(x,K)|$. In particular the weights $1+m(x,y)$ are positive integers bounded in terms of $D,K$.

For clarity, the normalized weighted drift obtained this way is
$$
 b_Y(x)=\frac{\sum_{x\to y,\ y\in Y}(1+m(x,y))-\sum_{u\to x}(1+m(u,x))}{\deg(x)}
       =\Delta f(x)-\frac{1}{\deg(x)}\sum_{z\notin Y,\ z\sim x}t(x,z),
$$
where $\Delta$ is the nonlazy walk generator. For any $x\to y$ in $Y$ let $U$ be the outward closure of all exterior neighbors of $x$ whose final bits at $x$ are one. Then $U$ is disjoint from $Y$, and $h=f-\mathbf1_U$ is 1-Lipschitz. Every exterior neighbor of $y$ in $U$ has final bit one at $y$, by the incidence arrow condition. Thus
$$
 b_Y(x)\ge\Delta h(x)\ge\Delta h(y)\ge b_Y(y).
$$
The middle comparison is the curvature inequality. The hypotheses of the [bounded-flow criterion](../bounded-flow.md) now hold, proving the proposition.

It also suffices to bound, at each oriented edge $x\to y$, the smaller of the following two numbers. The first is the number of initial one-incidences having a directed path to some incidence at $x$. The second is the number of initial zero-incidences accessible by a directed path from some incidence at $y$. Include length-zero paths. Indeed each unit crossing the edge uses a distinct initial incidence of each kind.

### Sufficient conditions without hereditary sets

For each incidence path of length $k$ counted by the proposition, denote its successive incidences by $(v_i,z_i)$, $0\le i\le k$. The first vertices form a geodesic of length $k$. Concatenating the paths on the second vertices gives a geodesic from $z_0$ to $z_k$ of length $k-1$ entirely outside $Y$. Moreover
$$
 d(v_0,v_k)=d(v_0,z_k)=d(z_0,v_k)=k,
 \qquad d(z_0,z_k)=k-1.
$$
Indeed, the second equality follows from the values of $f$ and the path through $z_0$. For the third, a shortest path of length $k-1$ would be outward from $z_0$ to $v_k$ and violate heredity. The path through $z_k$ has length $k$. Consequently a uniform bound on $k$ for all adjacent pairs $v_0\sim z_0$, $v_k\sim z_k$ with this distance pattern suffices. One may require also the paths of adjacent pairs described above.

Another sufficient condition uses only short cycles. An incidence arrow with initial bits $1,0$ gives a triangle, since $z=z'$. The types $0,0$ and $1,1$ give a simple cycle of length four. Type $0,1$ gives a simple cycle of length five. In each case the cycle contains the two incidence edges, and consecutive cycles share the intervening incidence edge. Simplicity follows since the intervening outward path is outside $Y$ while the two first vertices lie in $Y$.

In particular, suppose **no edge belongs both to a triangle and to a simple cycle of length four or five**. Every directed incidence path beginning at bit one and ending at bit zero contains an arrow of type $1,0$. Neither adjoining arrow can have that same type, so the short-cycle hypothesis excludes any adjoining arrow. The criterion holds with $K=1$. More generally it suffices that each component, under the relation generated by two edges belonging to a common simple cycle of length at most five, has uniformly bounded graph diameter whenever it contains a triangle. Indeed all edges of the path's first geodesic then belong to one such component, so its diameter bounds $k$.
