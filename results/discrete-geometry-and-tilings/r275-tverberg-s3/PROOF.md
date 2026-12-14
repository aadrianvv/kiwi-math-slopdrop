# Tverberg numbers in point-separable convexity spaces

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

An abstract convexity space $(X,\mathcal C)$ has $X\ne\varnothing$, contains $\varnothing,X$ among its convex sets, and is closed under arbitrary intersections. Write $\operatorname{conv}$ for the associated hull, $h$ for the Helly number (for finite families), $r$ for the Radon number and $r_k$ for the least $N$ such that every list of $N$ points admits a partition into $k$ nonempty parts whose hulls have a common point. Thus $r=r_2$; occurrences are labeled. A generator $\mathcal G\subseteq\mathcal C$ means that every convex set is an intersection of members of $\mathcal G$, not necessarily a finite intersection.

**Theorem.** If $r<\infty$ and $\mathcal G$ is a generator of finite VC dimension $d$, then for all $k\ge2$,
$$
 r_k\le C h(r+d) k
 \tag{1}
$$
with an absolute constant $C$. In particular, in every $S_3$-separable space,
$$
 \boxed{\quad r_k=O(hrk)=O(r^2k).\quad}
 \tag{2}
$$

Here $S_3$ requires that a point and a convex set not containing it can be separated by complementary convex halfspaces. The halfspaces then generate, and they cannot shatter $r$ labels since a Radon partition cannot be separated. Thus $d\le r-1$ in this application, and $h\le r-1$ by Levi's theorem.

**Scope and prior bounds.** This proves [Keller–Parvatikar–Tran, Conjecture 7.2, September 2026 version](https://arxiv.org/pdf/2608.06437v2#page=20) (renumbered [Conjecture 8.2](https://arxiv.org/pdf/2608.06437v3#page=27)). The previous $S_3$ estimate of [Cho–Holmsen–Jung–Liu, Theorem 1.3](https://arxiv.org/pdf/2607.29403#page=4) is $O(dh\log h)\,k$ for the halfspace VC dimension $d$ when $h\ge2$, hence $O(r^2\log r)\,k$. That estimate can still be stronger when $d$ is much smaller than $r$. The stronger separation axiom $S_4$ already has an $O(r^2k)$ bound by [Keller–Parvatikar–Tran](https://arxiv.org/pdf/2608.06437v3). Their box examples ([September version, Theorem 1.4](https://arxiv.org/pdf/2608.06437v2#page=4)) are finite, $S_4$ and also $S_3$, and for every sufficiently large $n$ have $r=\Theta(\log n)$ and $r_n=\Theta(r^2 n)$. Thus the quadratic coefficient in (2) is best possible **as a bound uniform in $k$**, not an assertion that the order is attained for every $k$; e.g. $r_2=r$. This is not an argument for the already refuted original Calder–Eckhoff conjecture, nor does it give a polynomial-in-$r$ bound for arbitrary convexities without a generator-dimension restriction.

The proof has two ingredients. First, a partition obstruction using many constraints from a *single* part can be replaced by an obstruction with one constraint per *independent* sample, via colorful Helly. Second, for the resulting lists of constraints, sparse failed-membership patterns admit a small family of approximate binary descriptions. Two lists with the same description must overlap on many failed memberships. This yields a common weight vector by Euclidean projection, permitting a VC test with no logarithmic loss.

## 1. Reduction to independent samples

We can suppose $h\ge2$ and $r\ge3$, since $h=1$ implies $r_k=k$. Use the bound
$$
 M=h2^r
$$
for the colorful Helly number from [Keller–Parvatikar–Tran, Theorem 1.1](https://arxiv.org/pdf/2608.06437v2#page=3): given $M$ finite nonempty families of convex sets, each family having empty intersection, there is a choice of one member from each with empty intersection.

Let $Y$ be a finite set of labels for a list in $X$ and $N=|Y|$. We refer to subsets of $Y$ as lists of the corresponding points. For each trace $T\subseteq Y$ of a member of $\mathcal G$, let $C_T$ be the intersection of **all** members of $\mathcal G$ of that trace. Then $C_T$ is convex, with trace $T$, and
$$
 \operatorname{conv}(B)=\bigcap_{T\supseteq B} C_T
 \qquad(B\subseteq Y),
 \tag{3}
$$
where only realized traces occur. This follows by grouping all generators containing $B$ by trace. In particular the displayed intersection is finite, though its factors need not be generators. This step avoids any compactness assumption. The trace family on $Y$ has VC dimension at most $d$, since repeated points cannot be independently labeled.

We will prove the following sampling statement. All randomness in it is on the finite label set, not on the space $X$.

**Sampling lemma.** For any absolute $A>0$ there is an absolute $K=K(A)$ such that, with $n=\lceil Kh(r+d)\rceil$, for any $1\le t\le h$ and any $Y$ of size at least $n$, the following event has probability at most $\exp(-A h(r+d))$ for independent uniform $n$-subsets $B_1,\ldots,B_t$ of $Y$:
$$
 \exists\, T_1,\ldots,T_t:\qquad
 B_i\subseteq T_i\ (1\le i\le t),\qquad
 \bigcap_{i=1}^t C_{T_i}=\varnothing .
 \tag{4}
$$

Assume the lemma, with $A=10$. Take $N=2kn$ and suppose the list has no $k$-partition as desired. In any equipartition of the labels into $2k$ numbered parts, no $k$ of their hulls have a common point, since the unused parts could then be distributed arbitrarily. Pack disjoint bundles of at most $h$ parts with empty hull intersection until fewer than $k$ parts remain: each step is possible by Helly. There are more than $k/h$ bundles. For each bundle collect the factors from (3) for its parts, recording the originating part for each factor. This is a finite family with empty intersection.

Take $M$ independent uniform equipartitions, form such a packing deterministically in each, and independently select a uniformly random packed bundle per partition. Colorful Helly on the $M$ selected families, then ordinary Helly, give $1\le t\le h$ distinct partitions and one factor from each whose intersection is empty. Each factor comes from a part in its selected bundle.

For fixed distinct partitions and fixed originating part numbers, the $t$ parts are independent uniform $n$-subsets, so (4) has probability at most $\exp(-10h(r+d))$. Conditional on all partitions, the probability that all specified parts are in the selected bundles is at most $(h/k)^t$, by the disjointness of the packing in each partition. Thus a union bound for this certain event gives
$$
 1\le \sum_{t=1}^h \binom Mt(2k)^t(h/k)^t e^{-10h(r+d)}
 \le h(2hM)^h e^{-10h(r+d)}<1,
$$
using $h<r$. This contradiction proves (1) once the sampling lemma is established.

## 2. Two elementary sampling facts

We give details to specify the dependence on all dimensions. Logarithms are natural except where indicated.

**VC hitting.** Let a class $\mathcal D$ of subsets of a finite probability space have VC dimension at most $v\ge1$. For a fixed set $L$ of probability $a$ and $0<b\le a$, $m$ independent draws hit every $D\cap L$ with $D\in\mathcal D$ and probability at least $b$, except with probability at most $3\exp(-c m b)$, provided
$$
 mb\ge C_0 v\log(2a/b),
 \tag{5}
$$
for absolute constants $c>0,C_0$.

Indeed with probability at least $1-\exp(-ma/8)$ there are at least $s=\lfloor ma/2\rfloor$ draws in $L$. Their first $s$ values are independent under the conditional law on $L$. Set $\epsilon=b/a$. For $s$ such draws and an independent second sample of size $s$, if the first sample misses a range of conditional mass at least $\epsilon$, choose one such range; with conditional probability at least $1/2$ the second sample hits it at least $s\epsilon/2$ times, by the binomial tail bound. Randomly splitting the combined $2s$ draws into two equal groups and using Sauer–Shelah bounds this joint event by
$$
 (2es/v)^v\, 2^{-s\epsilon/2}.
$$
Indeed there are at most $(2es/v)^v$ range traces on the positions, and all occurrences in the specified trace must fall into the second group. For $C_0$ large, $s\epsilon\ge (C_0/3)v\log(2/\epsilon)$, so $v\log(2es/v)\le (\log 2)s\epsilon/4$ (write $s/v=(s\epsilon/v)/\epsilon$). This proves the assertion with absolute constants.

**Approximate binary descriptions.** A partial binary function has values $0,1,*$, where $*$ is unspecified. A partial class shatters a set if all its binary labelings are realized there **without** unspecified values. If its VC dimension on $Y$ is at most $r$, there is a fixed rule which, from $s$ independent uniform training positions in $Y$ and the values there of any fixed member $f$ (including $*$), predicts a total binary function $g$ with
$$
 \mathbb E\left[\frac1N\#\{y:f(y)\ne *,\ g(y)\ne f(y)\}\right]
 \ \le\ \frac r{s+1}.
 \tag{6}
$$
For fixed training positions there are at most $3^s$ predictions. We recall the one-inclusion argument (see [Alon–Hanneke–Holzman–Moran, *A Theory of PAC Learnability of Partial Concept Classes*](https://arxiv.org/pdf/2107.08444)).

For ordinary binary vectors of VC dimension at most $r$ on a coordinate set, the graph joining pairs differing in one coordinate has at most $r$ times as many edges as vertices. To see this, split at one coordinate into projected families $F_0,F_1$. The edge count is at most the sum of the edge counts on their union and intersection, plus $|F_0\cap F_1|$; these two classes have dimensions at most $r$ and $r-1$, respectively. Induct on the number of coordinates, with the edgeless case $r=0$ immediate. The bound applies to every subfamily, so Hall's theorem assigns each edge to an endpoint with at most $r$ assignments per vertex (use $r$ copies of each vertex). Orient edges away from their assigned endpoints.

Discard unspecified training values and predict any seen specified label correctly. For an unseen query, take the distinct specified training positions together with the query and form the class of binary restrictions there of partial functions specified on **all** those positions. Use an orientation as above fixed only by this set of positions and the class. If the training labels allow two extensions, predict the query label at the head of their edge; if one, use it, and if none, predict arbitrarily. On any list of $s+1$ draws labeled by $f$, leave out each draw in turn. Only a unique occurrence of a specified position can contribute an error counted in (6). For all these queries the same set of distinct specified positions occurs, and the true restriction can lose on at most $r$ outgoing edges. Exchangeability gives (6).

## 3. A weighted VC test

For fixed $t$ consider $\Omega=Y\times[t]$ with uniform probability $\mu$. Associate to a tuple of traces its failed-membership set
$$
 D=\{(y,i): y\notin T_i\}.
$$
The class of all such sets has VC dimension at most $dt$: on each slice $i$ a shattered set must have at most $d$ labels. Use the bound $v=(d+1)t$ for convenience.

Suppose $\mathcal D$ is any nonempty subfamily in which
$$
 |D\cap D'|\ge N/2 \qquad(D,D'\in\mathcal D).
 \tag{7}
$$
Then $m=\lfloor nt/2\rfloor$ independent uniform draws in $\Omega$ hit every member of $\mathcal D$ except with probability at most $C_1\exp(-c_1 n)$, for absolute $C_1,c_1>0$ provided $n\ge C_2 v$ for an absolute $C_2$.

To prove this take $q$ of least Euclidean norm in the convex hull of the indicator vectors $\mathbf 1_D$ in $\mathbb R^\Omega$. Put $p=\int q^2\,d\mu$. Expanding a convex combination twice and using (7) gives $p\ge1/(2t)$. Differentiating the squared norm along the segment from $q$ to $\mathbf 1_D$ at $q$ gives
$$
 \int_D q\,d\mu\ge p\qquad(D\in\mathcal D).
 \tag{8}
$$
For $j\ge0$ let $L_j=\{2^{-j-1}<q\le2^{-j}\}$, $a_j=\mu(L_j)$ and $b_j=2^{j/2}p/4$. Then $a_j\le4^{j+1}p$. For each $D$, some $j$ has $\mu(D\cap L_j)\ge b_j$, since otherwise the integral in (8) is at most $\sum_{j\ge0}2^{-j} b_j<p$.

For $b_j\le a_j$ we have $\log(2a_j/b_j)=O(1+j)$, whereas $m b_j\ge n2^{j/2}/24$ for $n\ge6$. Thus (5) holds simultaneously at all relevant scales if $n\ge C_2 v$ with $C_2$ sufficiently large. The sum of the failure probabilities is at most $\sum_{j\ge0}3\exp(-cn 2^{j/2}/24)\le C_1\exp(-c_1 n)$, as asserted.

## 4. Grouping the obstructions

Only tuples with $\bigcap_i C_{T_i}=\varnothing$ are considered now. Write
$$
 A_D(y)=\{i:(y,i)\in D\}.
$$
This is nonempty at every $y$. Put
$$
 \ell=\max\{1,\lfloor(\log_2(2h))/16\rfloor\}.
$$
Call a tuple dense if $|D|\ge N\ell/8$ and sparse otherwise. Dense tuples have $\mu(D)\ge \ell/(8t)$. If this threshold is at most $1$, (5) on all of $\Omega$ applies: $m\ell/(8t)\ge n\ell/24$, while $\log(16t/\ell)=O(\ell)$ since $t\le h$. Thus for $n\ge C_3 v$ the probability of missing some dense tuple is at most $3\exp(-c_3 n)$ for absolute constants. If the threshold exceeds $1$ there are no dense tuples.

Choose masks $J_1,\ldots,J_B\subseteq[t]$ so that for every two disjoint nonempty subsets $U,V$ of $[t]$ each of size at most $\ell$, some $J_b$ contains $U$ and avoids $V$. We may take
$$
 B=\left\lceil4^\ell\big(2\ell\log(h+1)+1\big)\right\rceil,\qquad B^2=O(h).
$$
Indeed a uniform random mask succeeds for a fixed pair with probability at least $4^{-\ell}$ and there are at most $(h+1)^{2\ell}$ ordered pairs (pad sorted lists with zeros). A union bound proves existence, and $B^2=O((2h)^{1/4}\log^4(2h))=O(h)$.

For any mask $J$ associate the following partial binary function to $D$:
$$
 f_{J,D}(y)=
 \begin{cases}
  1 & A_D(y)\subseteq J,\\
  0 & A_D(y)\subseteq [t]\setminus J,\\
  * & \text{otherwise}.
 \end{cases}
$$
The $1$-labels lie in $\bigcap_{i\notin J}C_{T_i}$ and the $0$-labels in $\bigcap_{i\in J}C_{T_i}$. These are disjoint convex sets. Therefore the partial class for each fixed mask has VC dimension less than $r$: a shattered $r$-list would realize the two sides of its Radon partition, a contradiction. This argument does not require the complements of $C_T$ to be convex.

Independently of the draws in $\Omega$, choose a training list of $s=\lceil32 rB\rceil$ uniform independent labels per mask, common to all tuples. Use (6) for the $B$ classes. Call $D$ good for the training lists if the union of the sets of errors on specified labels over all its masks has size at most $N/8$. Each fixed $D$ is good with probability at least $3/4$, since the expected size of this union is at most $NBr/(s+1)\le N/32$.

With the training positions fixed, group the good sparse tuples by equality of all $B$ predicted binary functions. There are at most
$$
 3^{Bs}\le\exp(C_4 rh)
 \tag{9}
$$
groups, by $B^2=O(h)$. Every group satisfies (7). Indeed for two such tuples, at most $N/4$ labels in total are exceptional due to training errors. At most $N/4$ further labels have $|A_D(y)|>\ell$ or $|A_{D'}(y)|>\ell$, by sparsity. On any remaining label the two sets cannot be disjoint: a distinguishing mask would give different specified values, yet both predictions agree there and are correct. Hence the two failed-membership sets share at least one pair over each of at least $N/2$ labels.

## 5. Completing the sampling lemma

For $m=\lfloor nt/2\rfloor$ independent uniform draws in $\Omega$, the probability of missing a sparse tuple is at most $4/3$ times the probability of missing a good sparse tuple over both sources of randomness. Indeed, if a tuple is missed, fix one such sparse witness before revealing the independent training lists; it has probability at least $3/4$ of being good. Conditional on training positions, (9) and the weighted VC test bound the probability of missing a good sparse tuple by $C_1\exp(C_4rh-c_1 n)$. Together with the dense estimate, the probability of missing any obstruction is at most
$$
 C_5\exp(C_4 rh-c_5 n)
 \tag{10}
$$
provided $n\ge C_6(d+1)t$ for suitable absolute constants.

It remains to pass to the sampling law in (4). First take $n$ independent draws with replacement in each of the $t$ groups. From their distinct labels, complete each group uniformly to an $n$-subset, independently across groups. The resulting subsets have the required law by symmetry, and containment in traces is only harder after completion. For the with-replacement samples, generate an independent list of $m$ group numbers uniform in $[t]$ and use the successive available draws in each indicated group. The event that no group is used more than $n$ times has probability at least $1-t\exp(-c_6 n)\ge1/2$ by a binomial tail bound for sufficiently large $K$. It is independent of the original with-replacement samples. On this event, a missed obstruction in the original samples remains missed in the indicated draws. Extending the samples by fresh independent draws in case of overflow, the indicated draws paired with their group numbers are unconditionally independent and uniform on $\Omega$. Therefore the probability in (4) is at most twice (10).

Since $t\le h$ and $n=\lceil K h(r+d)\rceil$, all the size conditions and the desired bound $\exp(-A h(r+d))$ follow by taking $K$ sufficiently large depending only on $A$. This proves the sampling lemma and the theorem.
