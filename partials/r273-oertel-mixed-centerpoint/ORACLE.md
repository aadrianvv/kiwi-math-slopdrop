# Full-information first-order query complexity at fixed integer dimension

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This is an application of [mixed-integer centerpoints with a bound independent of the continuous dimension](PROOF.md). The conclusion is about **oracle calls**, not the arithmetic cost of finding a centerpoint or implementing a cutting-plane method in finite precision.

The [sharp exponential-rate companion](EXPONENTIAL-RATE.md) improves the stated upper factor below from (n+2)4^n to (n+2)2^n by the same oracle algorithm.

## Model and statement

We use the feasible case of [Basu–Jiang–Kerger–Molinaro, *Information Complexity of Mixed-integer Convex Optimization*, Definitions 3–6](https://arxiv.org/pdf/2308.11153#page=2). For $n,d\ge1$, minimize a finite convex $f:\mathbb R^{n+d}\to\mathbb R$ over
$$
 C\cap(\mathbb Z^n\times\mathbb R^d)\ne\varnothing,
 \qquad C\subseteq[-R,R]^{n+d}\text{ closed and convex}.
$$
The restriction of $f$ to each fiber $\{x\}\times[-R,R]^d$ for integral $x$ in the box is $M$-Lipschitz in the infinity norm. The slice of $C$ at the integer part of an optimum contains a closed infinity-norm ball of radius $\rho$ in the $d$ continuous variables. One such optimum suffices for our upper bound. No optimum, interior point or feasible seed is supplied.

At a point $z$ in the box a query may ask for any one of:

* the vector $0$ if $z\in C$, otherwise a unit vector $g$ with $g\cdot(z'-z)<0$ for all $z'\in C$;
* $f(z)$;
* one subgradient $g\in\partial f(z)$.

These are exact responses. A chart specifies which valid vectors are returned for each point and instance. The upper bound works for every choice; the lower bound uses a fixed hard chart. Count deterministic queries, with unrestricted calculations on prior answers. The target is a feasible point of objective at most $\min f+\varepsilon$, common to every promised instance consistent with the transcript. Let $Q$ be the worst over charts of the optimal worst-case query count.

**Theorem.** Assume $0<\rho\le R$, $M>0$ and $0<\varepsilon\le MR/2$. Put
$$
 L=n\log(2\lfloor R\rfloor+1)+d\log(R/\rho)+d\log(MR/\varepsilon).
$$
Then, with absolute implied constants,
$$
 \Omega(L)\ \le Q\ \le O\big((n+2)4^n L\big).
 \tag{1}
$$
Thus $Q=\Theta_n(L)$ for every fixed number $n$ of integer variables. In particular for $R\ge1$ and $0<\varepsilon\le M/2$ this is
$$
 Q=\Theta_n\!\left(d\log\frac{MR}{\min\{\rho,1\}\varepsilon}\right).
$$
Indeed $\log(MR/\varepsilon)\ge\log(2R)$ there, so the logarithm in this last display lies between half and all of $\log(R/\rho)+\log(MR/\varepsilon)$, and the integer term in $L$ costs only a fixed-$n$ factor.

For comparison, [Basu–Jiang–Kerger–Molinaro, Table 1 and Corollary 8](https://arxiv.org/pdf/2308.11153#page=5) give the prior full-information upper bound with factor $2^n d(n+d)$ before their logarithm, and a lower bound with factor $2^n d$. The improvement here is the growth in $d$ at fixed $n$, not optimal dependence on $n$. We give the simpler lower bound needed for (1) directly, to make its parameter range explicit. We do not address binary or approximate queries.

## Upper bound

Write $\mu$ for mixed-integer volume, the sum of $d$-volumes over integral slices. By the companion theorem, a positive-mass compact convex set $P$ contains a mixed-integer point $p$ at which every containing closed halfspace has at least the fraction
$$
 \eta=\frac{9}{32e(n+2)\log4}\,4^{-n}
$$
of its mixed volume. The selection can be deterministic: the eligible locus is compact, by enlarging any testing halfspace slightly and then using continuity of finite measure from above along limits of eligible points. Take its lexicographic minimum. The set $P$ below is known from the transcript, not accessed by extra queries.

Start with the entire box as $P$, maintaining the best feasible point queried. Until stopping, choose $p$ as above and query separation.

* If infeasible, use the returned $g$. Every feasible point satisfies $g\cdot(z-p)<0$.
* If feasible, query value and subgradient, record the point and use the returned subgradient $g$. Every point with strictly smaller objective satisfies $g\cdot(z-p)<0$. If $g=0$, return $p$.

Update by a closed halfspace as follows. If $g$ has a nonzero continuous component, keep $g\cdot(z-p)\le0$. The boundary has zero $\mu$-mass in the box, by taking each of its finitely many integer slices. Otherwise the boundary may have positive mass. In that case the pairing has a **finite** set of values on the mixed-integer points in the box, obtained by enumerating integer labels. Keep $g\cdot(z-p)\le b$, where $b$ is the largest strictly negative such value. This retains all strictly preferred mixed-integer points; if no negative value exists, take the updated set to be empty. Thus in either case the update intersects $P$ with a known closed cut or empties it and leaves at most $(1-\eta)\mu(P)$, by testing the closed halfspace $g\cdot(z-p)\ge0$. In particular no separation margin beyond strictness is required.

Put $t=\varepsilon/(4MR)$ and
$$
 T=1+\left\lfloor\eta^{-1}\left(n\log(2\lfloor R\rfloor+1)+d\log\frac R{\rho t}\right)\right\rfloor.
$$
Stop upon zero mass or after $T$ updates, and return the best recorded point. To verify correctness, suppose no recorded point were $\varepsilon$-optimal, including the possibility of no records. Let $(x^*,y^*)$ be the optimal point from the promise and let $D$ be the radius-$\rho$ box in that same feasible fiber. Every point
$$
 (x^*,(1-t)y^*+t y),\qquad y\in D,
$$
is feasible and has objective excess at most $2MRt=\varepsilon/2$. All are strictly preferred at each objective cut, so they all survive. Their mixed volume is $(2\rho t)^d$. This contradicts zero remaining mass or, after $T$ updates,
$$
 \mu(P)\le e^{-\eta T}(2\lfloor R\rfloor+1)^n(2R)^d<(2\rho t)^d .
$$
The same transcript therefore certifies the same returned point for all consistent instances. There are at most $3T$ queries, proving the upper bound since $\log(1/t)=\log(4MR/\varepsilon)$.

## Lower bound on the stated range

The following two families use one chart, defined separately on disjoint families of instances and extended arbitrarily elsewhere. A lower bound for the worse of them is at least half the sum of their individual lower bounds.

### Hidden feasible boxes

Use $f=0$. Fix each of the first $n$ coordinates to a hidden integer in $[-R,R]$. In each continuous coordinate independently impose a hidden interval of radius $\rho$, with center among
$$
 -R+\rho+4j\rho,\qquad
 0\le j\le\lfloor(R-\rho)/(2\rho)\rfloor,\quad j\in\mathbb Z .
$$
There are $J=1+\lfloor(R-\rho)/(2\rho)\rfloor$ choices, giving disjoint intervals. This product set $C$ meets the promise. At an infeasible point the chart returns the signed unit coordinate vector for the **first** violated constraint, with sign pointing toward the query point. This gives strict separation. Value and subgradient answers are constant.

Maintain a product of still possible choices. On a separation query find the first coordinate at which some remaining choice is violated. Earlier coordinates are feasible for every remaining choice. In this coordinate with $m$ choices, at most one contains the queried value. Retain the larger of the sets strictly to its left and strictly to its right and answer accordingly. At least $m/3$ choices survive for $m\ge2$, and the sole choice survives for $m=1$. If no coordinate qualifies, answer membership. The surviving product always gives the same transcript under the specified chart.

Two distinct products of selected hidden coordinates have disjoint feasible sets. Consequently one needs at least
$$
 \frac{n\log(2\lfloor R\rfloor+1)+d\log J}{\log 3}
$$
queries in the worst case. For $R/\rho\ge16$ we have $\log J\ge\tfrac12\log(R/\rho)$; otherwise $d\log(R/\rho)$ is bounded by $4d\log(MR/\varepsilon)$.

### Nested one-dimensional objectives

Use $C=[-R,R]^{n+d}$ and $f(x,y)=\max_{1\le i\le d} f_i(y_i)$, with $d$ independently hidden one-dimensional functions from the same finite family. The chart selects the least maximizing coordinate and returns its right derivative times the corresponding unit vector, a valid subgradient. Separation is trivial. We build a binary tree of choices of depth $D=\Omega(\log(MR/\varepsilon))$ with the following properties:

1. All leaves are convex, $M$-Lipschitz and have the same minimum in $[-R,R]$. Distinct leaves have disjoint $\varepsilon$-optimal sets there.
2. For every unfinished prefix and every scalar query $u$, the greatest possible value at $u$ among descendant leaves is attained throughout one child subtree, with the same right derivative throughout that subtree.

For $2\le MR/\varepsilon<32$, take the depth-one tree with leaves $M|u-R|$ and $M|u+R|$. Otherwise set $D=\lfloor\log_{32}(MR/\varepsilon)\rfloor$. Start with $M|u|$ and parameters $(a,h,s,r)=(0,0,M,R)$. At any node the current function agrees with $h+s|u-a|$ for $|u-a|\le r$ and dominates this cone everywhere. For the two children set
$$
 a'=a\pm r/4,\qquad h'=h+sr/2,\qquad s'=s/4,\qquad r'=r/8.
$$
The new function is the maximum of the old one and $h'+s'|u-a'|$. This new cone is strictly below the old cone for $|u-a|\ge r$ and above it on $|u-a'|\le r'$, where the old function equals the old cone. This proves the node invariant. All descendants leave the function unchanged outside the node interval and agree with it at the endpoints. By convexity, inside that interval every descendant is bounded by $h+sr$. In particular all functions are convex and $M$-Lipschitz.

At a split choose the child whose center is farther from $u$ (break ties arbitrarily). Then $|u-a'|\ge r/4>r'$, so further refinements there leave the value and derivative at $u$ unchanged. If $u$ is outside the nearer child's interval, the farther cone gives at least as large a value after taking the maximum with the old function. If $u$ is in the nearer interval, descendants there have value at most $h'+s'r'=h'+sr/32$, whereas the farther cone gives at least $h'+sr/16$. This proves property 2.

All centers remain in $[-R,R]$ by nested intervals. A leaf has minimum $h_D$ at its center, common in value to every leaf since $h,s,r$ do not depend on the signs. Its $\varepsilon$-optimal set is contained in the leaf interval since $s_D r_D=MR\,32^{-D}\ge\varepsilon$. Sibling intervals are disjoint, proving property 1.

For a query, take the largest possible scalar response among all coordinates and their remaining leaf choices, choosing the least coordinate attaining it. If that coordinate is unresolved, restrict just it to a child as in property 2. If resolved, no restriction is needed. This fixes both the objective value and the chart's subgradient: earlier coordinates had strictly smaller possible values, and later ones cannot exceed the chosen value. Thus even if both were given together at each query, at most one bit of prefix is fixed per query by this strategy. Distinct leaf tuples have disjoint sets of $\varepsilon$-optimal solutions, since the optimum is the common leaf minimum and every coordinate must be $\varepsilon$-optimal. In particular distinct tuples really give distinct instances. A consistent transcript cannot certify a common solution before $dD$ bits have been fixed.

This gives $\Omega(d\log(MR/\varepsilon))$. Combining the two families as above proves (1).
