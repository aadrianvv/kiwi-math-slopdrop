# Asymptotic strengthening: the full square-root deficit

Use §§1–3 of the companion on unrestricted partial affine planes. In the notation there the following improves the factor $1/2$ in front of $\sqrt q$ to $1$, for sufficiently large orders.

**Theorem.** For all sufficiently large $q$, every partial affine plane of order $q$ with $q^2+q-e$ lines and $0\le e<\sqrt q$ has a unique completion. In particular no condition on parallelism, point valencies, or special lines is required. The same replacement of the deficit condition by $0\le e_P<\sqrt q$ applies in the inversive consequence of the companion, by the same cited gluing theorem.

We show that the full net extracted there has deficit $d\le e+1$. Then §§2–3 of the companion apply without change: (5) forces a point of defect one since $(d-1)e\le e^2<q$, and any two transversals meet at most once unless identical since $(d-1)^2<q$. The resulting new line is forced. Iterate with smaller $e$ and the same $q$. The case $e=0$ needs no argument.

Suppose along a sequence $q\to\infty$ we have $1\le e<\sqrt q$ and $d\ge e+2$. We use $o(1)$ along this sequence. The proof of §1 of the companion through the inequality $f(q-2e+2)\le e(q-1)$ only used $e<(q+1)/2$. So there are $f\le 2e$ exceptional singular components, and
$$
                       d\le e+f\le 3e.
$$
Since $f\ge2$, the smallest exceptional singular component $\mathcal C$, of size $c$, satisfies
$$
 c\le q+\tfrac12 e(q-1),\qquad ec\le(1/2+o(1))q^2. \tag{6}
$$
Indeed at least $q+1-e$ singular components each occupy at least $q$ lines; these have at most $e(q-1)$ excess lines altogether.

Use $N[L]$ for the closed disjointness neighborhood of line $L$ and $H_L=\sum_{x\in L}h_x$ as before, so $|N[L]|=q-e+H_L$. For intersecting distinct lines $L,M$ with intersection $x$ we have
$$
 |N[L]\cap N[M]|\le H_L+H_M-e-h_x. \tag{7}
$$
Indeed $1+q^2-H_L$ lines meet $L$ (counting itself), and analogously for $M$. The lines meeting both number at most $(q+1-h_x)+(q-1)^2$, from the pencil at $x$ and pairs away from $x$. Subtract the union from $b$.

## 1. Spectral control of the largest defect sum

On the component $\mathcal C$ the adjacency operator has norm at most $q-1$. Apply to the all-ones vector and expand the squared norm:
$$
 \sum_{M\in\mathcal C} H_M+
 \frac{\sum_{M\in\mathcal C}(H_M-e)^2}{2(q-1)}\le ec. \tag{8}
$$
For each $L\in\mathcal C$, every full point lies on exactly one line of $N[L]$. Thus
$$
 \sum_{M\in N[L]} H_M \ge q|N[L]|-q^2=q(H_L-e)
$$
by counting incidences with nonfull points there. Hence the largest $H_L/q$ is bounded. Pass to a subsequence on which it tends to $z$, with $L$ a maximizing line. We have $|N[L]|/q\to1+z$. The first term of (8), divided by $q^2$, has lower limit at least $z$. For the second, the sum of $H_M-e$ over $N[L]$ is at least $q(H_L-e)-e|N[L]|$, so Cauchy–Schwarz on that neighborhood gives
$$
 z+\frac{z^2}{2(1+z)}\le\frac12.
$$
Consequently $z\le(\sqrt{13}-1)/6<0.44$, and eventually
$$
                 H_M\le0.45q\quad(M\in\mathcal C). \tag{9}
$$

## 2. A dense neighborhood contains a large clique

Choose $V\in\mathcal C$ with $H_V\le e$, possible by (8), and put $S=N[V]$, of size $q+O(e)$. We have
$$
                    \sum_{M\in S}H_M=O(qe). \tag{10}
$$
Indeed for a point $x\notin V$, the number of lines through $x$ disjoint from $V$ is $1-h_x+|U_x\cap V|$. Thus the left side is at most
$$
 H_V+\sum_{y\in V}\sum_{x\in U_y}h_x
 \le H_V+(q-1)H_V+H_V(d-1)e.
$$
The inequality uses (5) at each nonfull $y$ and $U_y=\varnothing$ at full points. This proves (10) since $d\le3e$.

By (7), every $M\in\mathcal C\setminus S$ has at most $H_M$ neighbors in $S$. Therefore (6) and (8) give
$$
 \sum_{M\in S}|N[M]\cap S|\ge |S|(q-e)-ec\ge(1/2-o(1))q^2.
$$
Let $S_0$ consist of the lines of $S$ with $H_M\le q^{3/4}$. It contains $V$ and omits $o(q)$ lines by (10), so the induced disjointness graph on $S_0$ has at least $(1/2-o(1))q^2$ ordered adjacent pairs. By (7), any nonadjacent pair there has at most $2q^{3/4}$ common neighbors.

It follows that $S_0$ contains a clique of size at least $q/4$. Here are details. In this induced graph $\Omega(q)$ vertices have degree at least $q/3$. Summed over all vertices, the numbers of unordered nonadjacent pairs in their open neighborhoods total $o(q^3)$, counting each pair by its common neighbors. Thus some vertex of degree at least $q/3$ has $o(q^2)$ nonadjacent pairs in its neighborhood. Delete from that neighborhood all lines with more than $q/12$ nonneighbors in it, losing $o(q)$ lines. Any two remaining lines have at least $q/3-2(q/12)-2$ common neighbors in the original neighborhood, so must be adjacent.

In fact $S_0$ itself is a clique. A line in $S_0$ outside the clique meets its members only in nonfull points: any such intersecting pair would be disjoint from $V$, impossible at a full intersection point. These points are distinct, so the line meets at most $q^{3/4}$ clique members. If it met even one, they would have at least $q/4-q^{3/4}$ common neighbors in the clique, contradicting (7).

## 3. Absorbing the whole component

Let $B$ be the union of the closed neighborhoods of $S_0$ in $\mathcal C$. A line $M\in B\setminus S_0$ meets members of $S_0$ only at distinct nonfull points, since some line of $S_0$ is disjoint from $M$ and from all the members it meets. By (9), $M$ has at least $(0.55-o(1))q$ neighbors in $S_0$. If it met any member, they would have at least that many common neighbors, contradicting the bound $0.45q+q^{3/4}$ from (7). Thus $M$ is disjoint from every member. Two such new lines must be disjoint also, since otherwise (7) would bound their common neighbors by $0.90q$, less than $|S_0|$.

Hence $B$ is a clique. No outside line can be disjoint from any member of $B$: it would have to meet every line in $S_0$ at distinct nonfull points, contrary to (9). Connectivity gives $B=\mathcal C$, but a singular clique has size $q$ and is a full parallel class, contrary to exceptionality. This proves the theorem. $\square$
