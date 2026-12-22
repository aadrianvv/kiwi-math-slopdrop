# Automatic parallelism and completion through the two-thirds deficit scale

This strengthens the companion results [explicit-deficit completion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/extremal/affine-plane-completion.md) and its [square-root strengthening](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/extremal/affine-plane-square-root.md). It needs only the basic centered-incidence bound from the first; we include the complete argument.

A partial affine plane of order $q$ is a family of $q$-subsets (lines) of a $q^2$-element point set, any two meeting in at most one point. Put $e=q^2+q-b$, where $b$ is the number of lines. Parallel means equal or disjoint; this is **not** assumed transitive.

**Theorem.** For every fixed $0<c<1$, for all sufficiently large $q$, if $0\le e\le c q^{2/3}$, parallelism is automatically transitive, and the plane admits a unique completion to an affine plane of order $q$ on its given points.

The final existence step is Dow's classical theorem: a partial affine plane with more than $q^2$ lines and transitive parallelism is completable. See [Grace–Metsch–Van de Voorde (2026), Theorem 2 and its attribution to Dow, Theorem 2.1](https://doi.org/10.1016/j.jcta.2026.106197). Their own recent stronger thresholds also assume transitive parallelism. The new argument concerns forcing that property. Their Theorems 3 and 4 summarize results under extra valency or full-line hypotheses or with deficit at most two. We make no optimality claim.

## 1. Defects and intersections

Write $r_x$ for the number of lines through $x$, $h_x=q+1-r_x\ge0$, and $U_x$ for the points other than $x$ unjoined to $x$ by a line. Put $W=\{x:h_x>0\}$, and call points outside $W$ full. Then
$$
 |U_x|=(q-1)h_x,\qquad \sum_x h_x=qe,\qquad |W|\le qe.
$$
Write $G$ for the disjointness graph on lines, with adjacency matrix $A$, and $N[L]$ for the closed neighborhood of $L$. Put $H_L=\sum_{x\in L}h_x$. Counting lines meeting $L$ yields
$$
 |N[L]|=q-e+H_L. \tag{1}
$$
Every full point lies on exactly one line of $N[L]$: for a full point outside $L$, its $q$ lines to points on $L$ leave exactly one other line. In particular two distinct intersecting lines $L,M$ with a common disjoint neighbor meet at a point of $W$. If $L\cap M=\{x\}$, then
$$
 |N[L]\cap N[M]|\le H_L+H_M-e-h_x. \tag{2}
$$
Indeed $1+q^2-H_L$ lines meet $L$, including $L$ itself. At most $q+1-h_x+(q-1)^2$ lines meet both $L$ and $M$, by counting through $x$ and by pairs off $x$. Subtract the union from $b$.

We work by contradiction along a sequence $q\to\infty$ with nontransitive parallelism and $1\le e\le c q^{2/3}$; all $o(\cdot)$ bounds are uniform over choices of lines and components in the indicated planes. In fact until §4 only $e=o(q)$ is needed.

**Uniform bound.** Every $H_L=o(q)$. To see this let $m=|N[L]|$ and let $a_x$ count lines of this neighborhood through $x$. The full points have $a_x=1$, so
$$
 \sum_{x\in W}a_x=q(m-q)+|W|,\qquad
 \sum_x a_x^2\le mq+m(m-1).
$$
The second bound counts pairs of lines meeting at a point. If $m>q$, Cauchy–Schwarz gives
$$
 (1-q/m)^2\le \frac{|W|}{q^2}(1+q/m)\le 2e/q=o(1).
$$
Thus $m\le(1+o(1))q$, while $m\ge q-e$ by (1). This proves the bound, and consequently every nonadjacent pair has $o(q)$ common neighbors by (2).

## 2. A nonclique component has sparse neighborhoods

A clique in $G$ of size at least $\eta q$ for a fixed $\eta>0$ is contained in a component that is itself a clique, for large $q$. Indeed any outside line $M$ adjacent to a member meets other members only at points in $W$, because it has a common disjoint neighbor with each member it meets. These intersection points are distinct, so there are at most $H_M=o(q)$ of them. If it met a member, the resulting nonadjacent pair would have at least $\eta q-o(q)$ common neighbors, impossible. Thus $M$ is adjacent to the whole clique. Any two such lines must also be adjacent by the same common-neighbor bound. This proves the assertion, for instance by taking the clique maximal.

For each $L$ in a nonclique component, the graph induced on $N[L]$ has $o(q^2)$ edges. Otherwise take a subsequence with a fixed positive edge density. There are then $\Omega(q)$ vertices of induced degree at least $\delta q$ for some $\delta>0$. Count unordered nonadjacent pairs in their induced open neighborhoods, summing over all centers. The total is $o(q^3)$, counting each pair by its common neighbors. Thus some center of degree at least $\delta q$ has $o(q^2)$ nonadjacent pairs in its neighborhood. Removing vertices with more than $\delta q/4$ nonneighbors in that neighborhood loses $o(q)$ vertices. Any two remaining vertices have at least $\delta q/2-2$ common neighbors there, so they are adjacent. This gives a forbidden linear-sized clique.

Consequently, for each such $L$ the edge boundary of $S=N[L]$ satisfies
$$
 |\partial S|\ge(1-o(1))q^2, \tag{3}
$$
since $|S|=(1+o(1))q$ and each vertex has degree $q+o(q)$.

## 3. A net of small deficit

The vectors $\mathbf1_L-\frac1q\mathbf1$ on the $q^2$ points have Gram matrix $(q-1)I-A$ and lie in dimension $q^2-1$. Thus every component has adjacency spectral radius at most $q-1$, and at least $q+1-e$ components attain it by Perron–Frobenius simplicity and nullity. Call these singular. Each singular component has at least $q$ lines, and the singular cliques are exactly the cliques of size $q$ that form components; they partition the points. Different such classes meet line by line once.

In any component $C$ the average degree is at most $q-1$, so by (1)
$$
 \sum_{K\in C} H_K\le e|C|.
$$
When $C$ is not a clique, choose $L\in C$ with $H_L\le e$. Every $K\in C\setminus N[L]$ has at most $H_K$ neighbors in $N[L]$ by (2). Therefore (3) gives
$$
 |C|\ge (1-o(1))q^2/e. \tag{4}
$$
The singular components together have at most $b-q(q+1-e)=e(q-1)$ lines beyond their first $q$ lines each. By (4) and $e=o(q)$, only $O(e^2/q)=o(e)$ of them are noncliques. Thus the singular cliques form a net of $q+1-d$ full parallel classes, where
$$
                         d\le (1+o(1))e. \tag{5}
$$
A line in that net has $H_K=e$ by (1).

## 4. Local charging ends the proof

At a point $x$, the sum of all $H_K$ for $K\ni x$ is
$$
 (q-h_x)h_x+qe-\sum_{y\in U_x}h_y.
$$
Every $y\in U_x$ is nonfull. Subtracting the net contributions gives
$$
 \sum_{K\ni x,\ K\text{ outside the net}} H_K
 \le (d-1)e-h_x(h_x-1)\le(d-1)e. \tag{6}
$$
Choose a nonclique component, with $L$ of $H_L\le e$ as in §3. Every line $K$ on the far side of the edge boundary of $S=N[L]$ meets $L$ at a nonfull point and is outside the net; it has at most $H_K$ neighbors in $S$. There are at most $H_L$ such possible intersection points. Charging each line to that point and using (3), (6), and (5) yields
$$
 (1-o(1))q^2\le|\partial S|\le H_L(d-1)e
      \le(1+o(1))e^3\le(c^3+o(1))q^2.
$$
This contradicts $c<1$, proving transitivity.

The cited Dow theorem now supplies a completion, since $e<q$. In any completion, each of its $e$ missing lines contains at least $q-(e-1)$ points on no other missing line. Each such point $x$ has $h_x=1$ originally, forcing that missing line to be $\{x\}\cup U_x$ in **every** completion. This proves uniqueness. $\square$
