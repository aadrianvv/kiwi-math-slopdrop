# Exact eventual formulas and finite extremizer lists for intersecting families of fixed covering number

Let $p_t(k)$ be the largest number of $t$-element covers of a $k$-uniform intersecting family of covering number $t$, over arbitrary finite grounds. A cover hits every edge; $\tau$ denotes its minimum size. Let $c(n,k,t+1)$ maximize the size of an intersecting family of $k$-sets on $[n]$ subject to $\tau\ge t+1$.

**Theorem.** For every fixed $t\ge2$ an effective finite procedure depending on $t$ alone gives:

* a monic polynomial $P_t\in\mathbb Z[k]$ of degree $t$ with $p_t(k)=P_t(k)$ for all sufficiently large $k$;
* a single expression
$$
 r+\sum_{a=0}^t\sum_b c_{a,b}\binom{n-1-ak-b}{k-1} \tag{1}
$$
with fixed integer data and finite support, equal to $c(n,k,t+1)$ for all $k\ge K_t$ and $n\ge C_t k^{t+1}$, with effective constants;
* a fixed finite list of templates giving **all** maximizing families in that range, up to relabelling. They all have $\tau=t+1$, so the same theorem holds under equality instead of the lower bound. Each is a point-star restricted to the sets hitting an inclusion-minimal non-star part of boundedly many edges, together with that part itself. Every template specifies only a bounded system of marked points and $t$ disjoint private blocks of sizes $k-d_i$, for fixed integers $d_i$.

The procedure is explicit below, not an efficient prescription for large $t$. In particular the list and expression require no optimization depending on the input $k,n$. Different templates may describe isomorphic families.

**Context and scope.** [FOT (1995), §2](https://n-tokushige.github.io/x/c1.pdf#page=3) already use a shrinking kernel, a small-cover base, and a support bound depending on $k$ and the covering number, not on $n$, in their covering-number-four theorem. [FOT (1996), formula (8)](https://www.renyi.hu/~pfrankl/j79.pdf#page=4) gives the general leading bound and their examples use the same apex construction as below. The present procedure needs the substantially stronger requirement that the non-apex edge count and the entire marked data be bounded in $t$ alone, with an exact comparison uniform in the indicated polynomial range of $n$.

[Frankl–Ota–Tokushige, JCTA 74 (1996), §3](https://www.renyi.hu/~pfrankl/j79.pdf#page=7) and [Frankl–Tokushige, *Invitation*, Conjecture 7.1](https://www.renyi.hu/~pfrankl/F_T_Invitation.pdf#page=24) concern these eventual growth problems. For fixed $t$ and large enough fixed $k$, the leading asymptotic in $n$ is known to be $p_t(k)\binom{n-t-1}{k-t-1}$, see [Patkós, §1, (1)](https://arxiv.org/pdf/2610.28029#page=2) and the original references there. [Frankl–Ota–Tokushige, CPC 7 (1998), Theorem 1.1](https://www.renyi.hu/~pfrankl/j82.pdf#page=4) imply
$$
 P_t(k)=k^t-b(t)k^{t-1}+\text{terms of degree at most }t-2
$$
with their core-deficit parameter $b(t)$. The cluster argument of their §2 is the structural input below, included with a loose near-extremal threshold. The eventual polynomial for $p_t$ alone follows quite directly by adding a bounded kernel for the tails. [Patkós, Theorem 1.1](https://arxiv.org/pdf/2610.28029#page=2) refutes the proposed coefficient $b(t)=\binom t2$ in general. We do **not** assert that coefficient, a joint polynomial in $k,t$, or any particular conjectured extremizer. Exact low covering numbers are also prior: see, in particular, [Frankl–Wang, covering number five](https://doi.org/10.1016/j.disc.2025.114546), determining that case for $k\ge69$, $n\ge5k^6$. The point here is an exact all-fixed-$t$ template theorem including the lower-order terms, not new leading asymptotics or explicit evaluation of each particular list.

## 1. A star with a near-optimal kernel

A minimal cover here means inclusion-minimal. For any $k$-uniform family, the number of minimal $j$-covers containing a prescribed $\ell$-set, $\ell\le j$, is at most $k^{j-\ell}$. Starting with the prescribed set, branch on adding any point of an edge not yet hit, stopping on reaching a cover or depth $j-\ell$. Every desired minimal cover is reached. The argument works also for families of rank at most $k$.

The maximum defining $p_t(k)$ exists by this bound. It can be attained on at most $2k^t$ points when $k\ge2$: take an inclusion-minimal subfamily still of covering number $t$. It has at most $1+k+\cdots+k^{t-1}$ edges, by keeping one edge not yet hit at each node of the same search from the empty set at levels $0,\ldots,t-1$. The retained edges rule out any smaller cover, so minimality forces them to be all the edges. No $t$-cover is lost in passing to a subfamily still of covering number $t$, even on restricting the ground to its support.

For fixed $t$ and sufficiently large $k$ we have
$$
 p_t(k)\ge k^t-\binom t2 k^{t-1}. \tag{2}
$$
Indeed, in [FOT (1998), Example 1](https://www.renyi.hu/~pfrankl/j82.pdf#page=3), orient $K_t$ as a tournament and take disjoint blocks of sizes $k$ minus the respective outdegrees. Each edge comprises one whole block and any one point of each of its out-neighbor blocks. The edges intersect. A set of fewer than $t$ points misses a block and can be avoided on the corresponding out-neighbors, while choosing one point in each block suffices. The product of block sizes gives (2).

Take a $k$-uniform intersecting family $G$ on $[n]\setminus\{x\}$ with $\tau(G)=t$. Define
$$
 \Phi_x(G)=G\ \cup\ \{A\in\tbinom{[n]}k:\ x\in A,\ A\text{ hits every edge of }G\}.
$$
If $G$ has more than $t k^{t-1}$ different $t$-covers and $n\ge 2k$, then $\Phi_x(G)$ is intersecting of covering number $t+1$. Indeed the apex with a $t$-cover suffices. A $t$-cover of the union would have to be a $t$-cover of $G$ omitting $x$. Some other $t$-cover of $G$ is disjoint from it, by the branching bound. Extend that other cover and $x$ to a disjoint star edge.

Write $L=\binom{n-t-1}{k-t-1}$ and $z=k^2/n$. Assume $k$ sufficiently large and $n\ge C_t k^{t+1}$, increasing the effective constant $C_t$ as needed, so $z\le1/2$. Apply the preceding construction with $G$ attaining $p_t(k)$ on the small support above. Counting the union of star extensions of its $t$-covers gives
$$
 c(n,k,t+1)/L\ \ge\ p_t(k)\big(1-(2^t-1)z\big). \tag{3}
$$
Indeed a fixed $t$-cover has at most $\binom td k^d$ others differing by $d$ new points, and the relative size of the common extension family is at most $(k/n)^d$. Summing these overcounts proves (3).

Conversely let $F$ attain $c(n,k,t+1)$. It is saturated: a $k$-set hitting all edges could be added without decreasing $\tau$. Its minimal covers of size at most $k$ form an intersecting family, since two disjoint ones could be extended to disjoint $k$-sets and saturation would put both in $F$. Every edge contains such a minimal cover. Let $B_j$ be the collection of its minimal $j$-covers. Every member meets any fixed shortest cover, so $|B_j|\le j k^{j-1}$. Thus
$$
 |F|/L\ \le\ |B_{t+1}|+ k^t\sum_{d\ge1}(t+1+d) z^d
 \ \le\ |B_{t+1}|+2(t+3)k^t z.
$$
It follows, for $C_t\ge 2^t+2(t+3)$, that
$$
 |B_{t+1}|\ge k^t-A k^{t-1},\qquad A=\binom t2+1. \tag{4}
$$
In particular $\tau(F)=t+1$. If $B_{t+1}$ had no common point, choose $D\in B_{t+1}$ and for each $y\in D$ choose $D_y\in B_{t+1}$ missing $y$. Every member hits $D$ at some $y$ and must also hit $D_y$, giving at most $(t+1)^2 k^{t-1}$ possibilities by branching. This contradicts (4).

Take a common point $x$ and let $G$ consist of the edges of $F$ avoiding $x$. Since removing $x$ from a member of $B_{t+1}$ covers $G$ and adjoining $x$ to a cover of $G$ covers $F$, we have $\tau(G)=t$. Saturation gives $F=\Phi_x(G)$. Its $B_{t+1}$ are precisely $x$ adjoined to the $t$-covers of $G$, so $G$ satisfies the near-optimal bound (4).

## 2. Bounded tails and no removable edges

Consider any such $G$, including a family attaining $p_t(k)$. Let $\mathcal T$ be its $t$-covers. We recall the argument of [FOT (1998), Lemmas 2.1–2.3](https://www.renyi.hu/~pfrankl/j82.pdf#page=5) in the form needed. If two edges have overlap $a$, a cover either hits that overlap or selects a point from each of the two differences. Thus
$$
 k^t-Ak^{t-1}\le|\mathcal T|\le a k^{t-1}+(k-a)^2 k^{t-2},
$$
so $\min(a,k-a)\le2A$. For $k>6A$, being at distance $k-a\le 2A$ is an equivalence relation by the triangle inequality and the gap. In any class, fix an edge $E$ and let $X$ be the intersection of the class. For each $y\in E\setminus X$ there is another class member missing $y$. At most $2A k^{t-2}$ covers have $y$ as their only point of $E$, since they must meet the difference of that member from $E$. Count a cover with weight $1/|T\cap E|$ at each $y\in T\cap E$. Thus $y\in E\setminus X$ gets at most $(k^{t-1}+2Ak^{t-2})/2$, and each other point at most $k^{t-1}$. By (4), $k-|X|\le4A=:D$.

There are at least $t$ classes because their common cores are nonempty. If there were $t+1$ classes, select an edge from each. Each $t$-cover would hit a pairwise overlap of the selected edges, so there would be at most $2A\binom{t+1}2 k^{t-1}$ covers, impossible for large $k$. Hence there are exactly $t$ classes with cores $X_1,\ldots,X_t$. The cores are disjoint, or one could cover with $t-1$ points. Each edge of class $i$ consists of $X_i$ and a tail of size $\le D$.

Take any inclusion-minimal $H\subseteq G$ still having covering number $t$. Then
$$
 |H|\le R:=t(1+D+\cdots+D^{t-1}). \tag{5}
$$
In each class of $H$, retain a subfamily preserving for every set of size $\le t-1$ whether it hits all the tails of that class. This takes at most $1+D+\cdots+D^{t-1}$ tails: branch to depth $t$ from the empty set on one unhit tail at each node, retaining that tail. Any set of size at most $t-1$ missing some original tail must miss a retained one: otherwise follow choices in the set until it is exhausted, which is impossible. An empty tail, if present, ends its branch immediately. Since meeting $X_i$ hits all class members and otherwise the tails decide, the union of retained edges still has covering number $t$. This proves (5) by minimality. It also shows that $p_t(k)$ is attained by such a bounded family.

For the optimal $F$ of §1, in fact $G=H$. Otherwise take $E\in G\setminus H$. Choose one point outside $E$ from each edge of $H$, obtaining a set $U$ disjoint from $E$ hitting $H$, with $|U|\le R$. Replacing $\Phi_x(G)$ by $\Phi_x(H)$ is allowed by the disjoint-cover argument in §1: $H$ retains all the $t$-covers of $G$. No star sets are lost, and at least
$$
 \binom{n-1-k-|U|}{k-1-|U|}
$$
new ones are gained by extending $U\cup\{x\}$ away from $E$. This exceeds $|G|\le t\binom nD$: for $k\ge R+D+2$ and $n$ sufficiently large compared with $k$, the gain is at least $\binom{\lfloor n/2\rfloor}{D+1}$. This contradicts optimality. Thus every extremizer has bounded inclusion-minimal non-star part, not just a bounded witness for its leading coefficient.

## 3. The list algorithm

The following enumeration depends only on $t$.

1. Choose $t\le r\le R$ edge labels $j$, partitioned into $t$ nonempty classes with class map $i(j)$. Choose a marked set $M$ of size at most $RD$, integers $0\le d_i\le (R+1)D$, and subsets $A_j\subseteq M$ with $|A_j|=d_{i(j)}$.
2. With new points $v_1,\ldots,v_t$, test the family of sets $\{v_{i(j)}\}\cup A_j$. Keep just systems of distinct intersecting edges, of covering number $t$, for which deleting any edge decreases the covering number. All tests are finite.
3. For each retained system, replace each $v_i$ by a private block $Y_i$ of $k-d_i$ points, disjoint from $M$ and from one another. Denote the resulting $k$-uniform family by $G$. Once all block sizes are positive these replacements preserve the tests: multiple points of one block in a cover would be redundant. The number of $t$-covers is the polynomial
$$
 \sum_{T}\ \prod_{\{i:v_i\in T\}}(k-d_i), \tag{6}
$$
where $T$ runs through the $t$-covers of the tested system. The all-private choice is the unique contribution of degree $t$. Each system is therefore feasible for both problems when $k$ is large, using $\Phi_x(G)$ for the second.

Every bounded family required in §2 is listed. Indeed put all points used by any tail in $M$; there are at most $RD$. The unmarked part of $X_i$ is the private block, and all other points of a class-$i$ edge are marked. The deficits $d_i$ are at most $D+RD$. This works also after shrinking to $H$: use the original cores. Every class must still occur by the covering number condition.

Maximizing (6) eventually amounts to taking the lexicographically greatest coefficient vector, read from highest degree. This gives $P_t$ and all maximizing inclusion-minimal templates for $p_t(k)$. For the second problem compute, for the template with $r$ edges,
$$
 |\Phi_x(G)|=r+\sum_{J\subseteq[r]}(-1)^{|J|}\binom{n-1-a_J k-b_J}{k-1},\qquad
 a_J=|i(J)|,\quad b_J=\left|\bigcup_{j\in J}A_j\right|-\sum_{i\in i(J)}d_i. \tag{7}
$$
Here $i(J)$ denotes the set of classes meeting $J$. This is inclusion-exclusion on unhit edges. It remains to compare these formulas once for all sufficiently large $k,n$ in the stated range.

## 4. A uniform comparison at polynomial ground size

Subtract two expressions (7), cancelling the empty $J$ terms. Write $c_{a,b}$ for the differences of the grouped coefficients; now $1\le a\le t$. If all vanish, compare the constants $r$. Otherwise let $s$ be the first index $q\ge0$ at which the polynomial
$$
 D_q(k)=\sum_{a,b}c_{a,b}\binom{ak+b}{q}
$$
is not identically zero. This is finite and less than the number of distinct shifts with nonzero coefficient, by Vandermonde over $\mathbb Q(k)$ applied to $ak+b$. Here and below the binomial with fixed lower index is the usual polynomial, including for negative upper argument. The difference of the binomial parts of (7) equals
$$
 \sum_{q=s}^{k-1}(-1)^q D_q(k)\binom{n-1-q}{k-1-q} \tag{8}
$$
by inclusion-exclusion on the forbidden $ak+b$ points. The comparison rule is the eventual sign of $(-1)^sD_s(k)$, with no reference to $n$.

To prove this uniformly, vanishing of the earlier polynomials also gives $\sum c_{a,b}(ak+b)^h=0$ for every $h<s$. Extracting coefficients shows that for each $0\le i\le s-t$,
$$
 \sum_{a=1}^t a^u \sum_b c_{a,b} b^i=0\qquad(0\le u<t).
$$
Indeed $h=i+u\le s-1$. Thus by Vandermonde in $a$, all the inner sums vanish. In the expansion
$$
 D_q(k)=\sum_{a=1}^t\sum_{\ell=0}^q \binom{ak}{q-\ell}
                      \sum_b c_{a,b}\binom b\ell
$$
only $\ell\ge\max(0,s-t+1)$ contribute. Therefore, for effective constants $M,N$ depending only on the two templates,
$$
 |D_{s+j}(k)|\le M N^j k^{t-1+j}\qquad(j\ge0).
$$
For instance, bound $|\binom b\ell|\le2^{|b|+\ell}$ and $\binom{ak}{q-\ell}\le(tk)^{q-\ell}$ and absorb the number of terms in an exponential in $j$. Divide (8) by $\binom{n-1-s}{k-1-s}$. The absolute tail for $j\ge1$ is at most
$$
 M k^{t-1}\sum_{j\ge1}(N k^2/n)^j < 1/3
$$
upon increasing $C_t$ in $n\ge C_t k^{t+1}$. For sufficiently large integer $k$ the first coefficient is a nonzero integer of constant sign. The normalized difference of the additive terms $r$ also tends uniformly to zero since $s$ is bounded independently of $k$, so the rule follows. Take maxima of the required constants over the finite list; all thresholds can be obtained from these inequalities and elementary polynomial root bounds.

Retaining the tied winners of this comparison gives the announced complete list and choosing any winner in (7) gives (1). In particular all these winners have the maximal $t$-cover polynomial: the coefficients $(-1)^qD_q$ for $q<t$ vanish and that for $q=t$ counts the difference of $t$-covers, by inclusion-exclusion on subsets of size $q$. $\square$


**Small check.** In [FOT (1995), Example 1](https://n-tokushige.github.io/x/c1.pdf#page=2) the six non-apex edges come from three cyclic cores of size $k-1$, each enlarged by either of two marked points in the next core. The private blocks thus have sizes $k-3$. The $64$ terms in (7) group into the following nonzero $(a,b,c_{a,b})$:
$$
 (0,0,1),\ (1,0,-6),\ (1,1,3),\ (2,-1,6),\ (2,0,-3),\ (3,-3,-1).
$$
Indeed, selecting a single class gives the two singleton choices and their pair; selecting two classes leaves only the edge choices of the class pointing outside the selected pair relevant to union size; selecting all classes gives the entire support. The coefficient at $q=3$ in (8) with its sign is $k^3-3k^2+6k-4$, as required. Formula (7) gives $42$ at $(k,n)=(4,10)$ and $1628$ at $(5,30)$ for this example, without invoking the large-parameter extremal theorem at those inputs.
