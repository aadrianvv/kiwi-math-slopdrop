# Logarithmic first-order depth throughout the polynomial-degree random graph range

> **Verification campaign (2026-12):** VERIFIED-AFTER-REPAIR (internal review) — [report](../../../review/reports/r328.md). This is not peer review or formal verification.

> **Research draft.** The unthinned case in Section 4 repairs the boundary case where the first near-return supplies no thinning marker. No claim of formal verification.

We address [Kim–Pikhurko–Spencer–Verbitsky, Conjecture 23](https://pikhurko.github.io/E/KimPikhurkoSpencerVerbitsky05rsa.pdf#page=26), also posed in [Pikhurko–Verbitsky, §8](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=47). Write $D(G)$ for the least quantifier depth of a first-order sentence defining the simple graph $G$ up to isomorphism. The language has adjacency and equality, **without counting**, constants, or order. The competing graph is not promised to have the same size.

**Theorem.** For every fixed $0<\epsilon<1$ there is a constant $C_\epsilon$ such that
$$
 \sup_{n^{-1+\epsilon}\le p\le1/2}
 \Pr\bigl[D(G(n,p))>C_\epsilon\log n\bigr]\longrightarrow0.
$$
Here logarithms are natural. This is the full range of the conjecture, with no regularity or limit assumption on $p=p(n)$.

The central issue is to make a vertex recognizable with only logarithmically many named parameters even when an individual adjacency bit has very little entropy. The proof constructs a common pool of vertices whose intersections with suitable balls can be tested using fresh independent marker vertices. For large $1/p$, successive neighborhood expansions and intersections with marker neighborhoods tune the pool size. Choosing a first near-return of the corresponding logarithms keeps all intermediate multiplicative losses summable. We stop *before* a final thinning, and use many independent tests in place of that thinning. Vertices spent during the construction are identified in reverse order.

## 1. Defining by labels

Suppose a graph $G$ has $m$ distinct marker vertices $\bar a$, and for each $x\in V(G)$ there is a formula with the markers as parameters, of depth at most $d$, which selects exactly $x$ in $G$. Then
$$
 D(G)\le m+d+2.
 \tag{1}
$$
Indeed, existentially name the markers. In the scope of these quantifiers require the labels to be nonempty, pairwise disjoint, each realized at most once, and to cover the domain. For each pair of labels specify the appropriate adjacency or nonadjacency between their realizations. These requirements use at most two nested quantifiers outside the labels. The labels need only work as designed in $G$: in any other satisfying graph the displayed requirements force the isomorphism. Formula length is unrestricted.

We use two observations repeatedly.

* A family of $k$ Boolean tests with distinct outcome vectors on a definable set $B$ gives singleton labels there: conjoin membership in $B$ with the desired test literals. The depth is the maximum, not the sum, of the depths of the tests and the membership formula.
* Suppose vertices of a set $S$ already have labels and the vertices of a disjoint definable set $U$ have pairwise distinct neighborhoods in $S$. They can now be individually labelled within $U$, using the tests
  $$
  \exists z\,(\text{label}_y(z)\land E(x,z)),\qquad y\in S.
  $$
  This adds at most one to the maximum depth, including the depth of the set predicate.

Put $L=\log n$, $q=1/p$ and $g=np=n/q$. Thus $q\ge2$, $g\ge n^\epsilon$ and $q\le n^{1-\epsilon}$. For a constant $M$ depending only on $\epsilon$, to be fixed in Section 5, use separate constructions for $q\le ML$ and $q>ML$. All marker sets used in either construction are fixed disjoint subsets of the labelled vertex set **before** exposing any edges. They are excluded from all pools and frontiers. We may choose the final formulas, including the indices of successful markers, after seeing the graph.

## 2. When $q\le ML$: a pool for bounded parity tests

Fix $C=10^4$, put $T=CqL$, and let
$$
 j=\lfloor\log_q(n/T)\rfloor,\quad \nu=nq^{-j},\quad
 a=\lceil qT/\nu\rceil .
$$
For all sufficiently large $n$, $T\le\nu<qT$, $j=O(L)$, and $a\le q+1$. Use $j$ markers, a further $a$ markers and a separate list of $k=\lceil K L\rceil$ test markers for a sufficiently large constant $K=K(M)$. On nonmarkers let $A$ consist of vertices adjacent to all of the first $j$ and at least one of the next $a$. Let $B$ consist of the remaining nonmarkers. These sets are quantifier-free given the markers.

Reveal just the edges used to decide $A$. Its size is binomial, with success probability $q^{-j}(1-(1-p)^a)$. Since
$$
 (1-e^{-1})T/\nu\le 1-(1-p)^a\le 2T/\nu,
$$
the binomial bounds give $T/4\le |A|\le4T$ with probability $1-o(1)$. In particular $|B|\ge n/2$. Conditionally, the edges between $A$ and $B$ are untouched. For $x\in B$ write $C_x=A\cap N(x)$. With conditional probability $1-o(1)$ simultaneously
$$
 |C_x|\le 8CL,\qquad
 |C_x\mathbin{\triangle}C_y|\ge CL/8\quad(x\ne y\in B).
 \tag{2}
$$
Indeed the individual mean is at most $4CL$ and the symmetric difference is binomial of mean $2p(1-p)|A|\ge CL/4$. The usual factor-two upper and half-mean lower Chernoff bounds suffice after a union bound.

For each fresh test marker $w$, use as bit of $x$ the parity of $|C_x\cap N(w)|$. No parity quantifier is needed: disjoin the exact odd sizes up to $\lceil8CL\rceil$, expressing each exact size $b$ by the existence of $b$ distinct witnesses and the nonexistence of $b+1$. This has depth $O(L)$ and is correct on (2). For $x\ne y$ the bits differ with conditional probability
$$
 \frac{1-(1-2p)^{|C_x\triangle C_y|}}{2}
 \ \ge\ \frac{1-\exp(-C/(4M))}{2}>0,
$$
by the binomial parity identity. The tests for different markers are conditionally independent since none of their edges to $A$ has been exposed. Choosing $K$ larger than four divided by this last positive constant separates every pair with high probability. Hence all of $B$ is labelled.

The vertices of $A$ have pairwise distinct neighborhoods in $B$ with high probability as well. This is a separate estimate conditional just on the partition, not on (2) or successful separation: failure is at most
$$
 n^2(1-2p(1-p))^{|B|}\le n^2 e^{-g/2}=o(1).
$$
Apply the second observation of Section 1 and label each marker by equality. This proves the claimed depth bound in this range.

## 3. When $q>ML$: deterministic choice of layer sizes

In this range $q\to\infty$ uniformly. Let
$$
 a=\log_q n,\qquad D_0=40,\qquad \eta=D_0/\log q.
$$
For sufficiently large $n$ we have $\eta<1/2$. Let $v$ be the first positive integer with $\|va\|\le\eta$, where $\|\cdot\|$ denotes distance to the nearest integer. By the pigeonhole principle $v\le\lceil1/\eta\rceil$. Write $va=h+\theta$ with $h$ an integer and $|\theta|\le\eta$. Set
$$
 k_0=0,\quad k_t=\lfloor ta\rfloor\ (1\le t<v),\quad
 k_v=h-1,\qquad b_t=k_t-k_{t-1}-1\ (1\le t\le v).
$$
The $b_t$ are nonnegative integers. For the last step use $a-\theta>1$, since $(a-1)\log q=\log g\ge\epsilon L>D_0$. In the same way $h>v$, but this only guarantees that $h\ge v+1$. We have
$$
 v=O(L),\qquad \sum_t b_t=h-1-v=O(L)
$$
by the bound on $v$ and $a=L/\log q$.

Define nominal sizes
$$
 s_t=n^t q^{-k_t},\qquad s_0=1,\qquad
 s_t=s_{t-1}gq^{-b_t}.
 \tag{3}
$$
Their useful properties are
$$
 e^{D_0}\le s_t\le q e^{-D_0}\ (1\le t<v),\qquad
 e^{-D_0}q\le s_v\le e^{D_0}q.
 \tag{4}
$$
Indeed, for $t<v$ the logarithms are $\{ta\}\log q$, where braces denote fractional part, and for $t=v$ the logarithm is $(1+\theta)\log q$. Moreover the intermediate logarithms are pairwise at least $D_0$ apart, by minimality of $v$ applied to differences of indices. Consequently
$$
 \sum_{1\le t<v}s_t^{-1/4}\le
 \frac{e^{-D_0/4}}{1-e^{-D_0/4}},\qquad
 \sum_{1\le t<v}s_t/q\le
 \frac{e^{-D_0}}{1-e^{-D_0}} .
 \tag{5}
$$
These bounds, rather than a constant loss per step, allow a growing number of steps.

First suppose $h\ge v+2$, so some $b_t$ is positive. The boundary case $h=v+1$, where all the $b_t$ vanish, will be handled separately in Section 4. Let $i$ be the last index with $b_i>0$ and let $r=v-i$. The last $r$ nominal steps multiply the size by $g$ each. Thus
$$
 s_i=s_v/g^r,\qquad g^r\le q,\qquad 0\le r\le R:=\lceil1/\epsilon\rceil .
 \tag{6}
$$
For $r>0$ the middle bound follows from (4) since $i<v$; for $r=0$ it is automatic. This leaves only a bounded distance to be handled in the fresh part of the graph.

## 4. Building the pool: exposure and retries

### The thinned case $h\ge v+2$

Reserve one starting marker $u_0$; for each $1\le t\le i$ a private block of $(b_t-1)_+=\max(0,b_t-1)$ markers; a common ordered reserve of $\lceil16L\rceil$ retry markers; and $\lceil K_\epsilon L\rceil$ test markers not used until Section 5. This is $O_\epsilon(L)$ vertices by Section 3. Put $U_0=\{u_0\}$. At step $t$ let $V_t$ be all nonmarkers except the already chosen $U_1,\ldots,U_{t-1}$. Write $N_t=|V_t|$ and $u=|U_{t-1}|$.

Form the candidate set $A_t$ of vertices in $V_t$ having some neighbor in $U_{t-1}$ and adjacent to every marker in the step's private block. To do so reveal all edges from $U_{t-1}$ and the block to $V_t$. Then:

* At $t=i$ stop with $A=A_i$, $B=V_i\setminus A$.
* At $t<i$ with $b_t=0$, take $U_t=A_t$.
* At $t<i$ with $b_t>0$, expose a fresh retry marker's edges to $A_t$. Accept if the number of its neighbors there differs from $|A_t|/q$ by at most the relative tolerance $\delta_t=s_t^{-1/4}$. Set $U_t$ equal to those neighbors on acceptance. Otherwise discard this marker and take the next unused one. Never reuse any attempted marker. Declare failure if the reserve is exhausted before the required successes.

All sets are first-order definable with the markers as parameters. An accepted marker is just named in the final description, with no logical test of whether its trial was good. Membership in $V_t$ excludes the fixed markers and a disjunction of earlier frontiers; the adjacency test to $U_{t-1}$ adds one nested quantifier. Thus all set predicates through $A,B$ have depth at most $i+O(1)$ by induction.

**Exposure invariant.** Just before step $t$, condition on the complete record of all earlier queries and outcomes, including failed trials. All edges inside $V_t$, from $U_{t-1}$ to $V_t$, and from unused markers (including all test markers and the current block) to $V_t$ are still independent Bernoulli-$p$ variables. At the first step the starting marker has not yet been used. Inductively, in forming $U_t$ we query only edges with an endpoint in the previous frontier or the current block or an attempted marker, all outside $V_t$. Thus no internal edge of $V_t$ is queried. The new partition of $V_t$ depends only on the revealed edges. Unused markers have no queries to these vertices. This proves the invariant, since at each adaptive query the choice is a function of the previous record and the queried edge was previously unexamined. In particular every failed trial merely uses edges incident to its own discarded marker; the next trial is binomial even conditional on all those failures.

We show with high probability that all steps succeed and that
$$
 \tfrac12 s_t\le |U_t|\le2s_t\quad(1\le t<i),\qquad
 \frac{q s_i}{6}\le |A|\le 5 q s_i,\qquad |B|\ge n/2 .
 \tag{7}
$$
Under the invariant the candidate count is binomial, with conditional mean
$$
 \mu_t=N_t q^{-(b_t-1)_+}\bigl(1-(1-p)^u\bigr).
$$
For comparison with (3), write $\lambda_t=q$ if $b_t>0$, and 1 otherwise. Then
$$
 \frac{\mu_t}{\lambda_t s_t}
 =\frac{u}{s_{t-1}}\frac{N_t}{n}
       \frac{1-(1-p)^u}{pu},\qquad
 1-u/q\le\frac{1-(1-p)^u}{pu}\le1
 \tag{8}
$$
for $u\ge1$, by the first two inclusion-exclusion bounds.

Work up to the first failed size estimate or exhaustion of the reserve. Whenever previous sizes are within their factor-two bounds, $N_t/n=1-o(1)$ uniformly, and in fact
$$
 \sum_{t\le i}(1-N_t/n)=o(1)
$$
over all such steps, since $O_\epsilon(L)+2\sum_{1\le j<v}s_j=O_\epsilon(L+q)$ vertices are excluded and $L(L+q)/n=o(1)$. Also $u/q\le 2e^{-D_0}+1/q$ by (4). In particular
$$
 \lambda_t s_t/3\le\mu_t\le 2\lambda_t s_t.
$$

At $t<i$ require $|A_t|$ to be within relative error $\delta_t$ of $\mu_t$. The conditional failure probability is at most
$$
 2\exp(-\lambda_t\sqrt{s_t}/9).
$$
For $b_t>0$ this has $\lambda_t=q>ML$; for $b_t=0$, $s_t=g s_{t-1}\ge n^\epsilon$. Hence the sum of the failure bounds is $o(1)$. When $b_t>0$ and this candidate estimate holds, each fresh trial has conditional mean $|A_t|/q\ge s_t/4$ and failure probability at most $2\exp(-\sqrt{s_t}/12)<1/4$ by (4). With $J=\lceil16L\rceil$ available trials and at most $v\le L+1$ required successes, exhaustion on good histories has probability at most
$$
 2^J (1/4)^{J-v}=o(1).
$$
Indeed, for each possible sequence of success/failure indicators leading to exhaustion, at least $J-v$ failures are required. At each such trial until stopping, on a history with the required preceding estimates the conditional probability of failure is at most $1/4$. Iteration gives the bound for that sequence, without conditioning on any future good event.

To check the factor-two induction itself, at a step satisfying the candidate estimate and, where needed, the successful trial estimate, $|U_t|/s_t$ equals the right side of (8) times at most two multiplicative factors in $[1-\delta_t,1+\delta_t]$. Therefore through any first potential violation at $t<i$,
$$
 \left|\log\frac{|U_t|}{s_t}\right|
 \le 2\sum_{j\le t}
       \left(1-N_j/n+\frac{|U_{j-1}|}{q}+2\delta_j\right)<\log 2 .
$$
For the last inequality use the preceding factor-two bounds only up to $t-1$, (5), and $|U_0|/q=1/q$. This rules out the first violation.

At the final step $i$ there is no trial. The candidate mean lies between $q s_i/3$ and $2q s_i$ and tends to infinity by (4). Relative error at most $1/2$ holds with probability $1-o(1)$. Also $\mu_i/N_i\le u/q\le 2e^{-D_0}+1/q$, giving $|B|\ge n/2$ for large $n$. This proves (7). Combining it with (4) and (6) gives
$$
 \alpha\, q^2/g^r\le |A|\le\beta\, q^2/g^r,\qquad
 \alpha=e^{-D_0}/6,\quad \beta=5e^{D_0}.
 \tag{9}
$$

### The unthinned case $h=v+1$

Here no positive $b_t$ is available. For example, $p=n^{-1/2}$ gives $a=2$, $v=1$ and $h=2$. Put
$
 \lambda=\frac{g^v}{q}=q^\theta\in[e^{-D_0},e^{D_0}],
 \qquad r=v-1,\qquad i=v+1 .
$
Indeed $g=n/q$, and $va=v+1+\theta$. Since $g\ge n^\epsilon$ and $g^v\le e^{D_0}q\le e^{D_0}n^{1-\epsilon}$, we have $v\le R$ for large $n$. In particular $g^r/q=\lambda/g=o(1)$, so the bounds in (6) on $r$ and $g^r$ persist. We require only those bounds, not a nominal value of $s_i$, in what follows.

Reserve two distinct starting markers in addition to the test markers of Section 5. Write $U_0^+,U_0^-$ for the respective singletons, and $U_j=U_j^+\cup U_j^-$. At each step $1\le j\le v$, let $V_j$ be the nonmarkers outside $U_1,\ldots,U_{j-1}$. Reveal the edges from $U_{j-1}$ to $V_j$. Put a vertex of $V_j$ in $U_j^+$ if it has a neighbor in $U_{j-1}^+$ and none in $U_{j-1}^-$; use the opposite test for $U_j^-$. In particular a vertex hitting both stays available. All these sets are definable with the starting markers and the fixed exclusions in depth $O_\epsilon(1)$.

As in the preceding exposure invariant, all edges from $U_{j-1}$ to $V_j$, inside $V_j$, and from the test markers to $V_j$ are fresh just before this step. We claim that simultaneously through step $v$, both frontiers at step $j$ have size $(1+o(1))g^j$ with high probability. Inductively the predecessor sizes $f_\pm$ are $(1+o(1))g^{j-1}$ and $|V_j|=(1-o(1))n$ since $g^v=O(q)=o(n)$. For the plus frontier the conditional success probability at each candidate is
$
 \bigl(1-(1-p)^{f_+}\bigr)(1-p)^{f_-}
      =(1+o(1))p g^{j-1},
$
because $p g^{j-1}\le\lambda/g=o(1)$. The same holds with the signs exchanged. The trials for each sign are independent across vertices, though the two signs at a given vertex are exclusive. Each conditional mean is $(1+o(1))g^j$, so relative concentration within $n^{-\epsilon/4}$ of the mean holds with failure probability $\exp(-\Omega(n^{\epsilon/2}))$. This proves the claim by bounded induction. In particular $|V_i|=(1-o(1))n$.

Finally expose the edges from $U_v$ to $V_i$. Take $A$ to consist of the vertices in $V_i$ passing the plus test at this step, and $B=V_i\setminus A$. Given the good preceding history the success probability is
$
 (1-e^{-\lambda})e^{-\lambda}+o(1)
$
uniformly, since $p\to0$ and $p|U_v^\pm|=\lambda+o(1)$. The function $(1-e^{-t})e^{-t}$ has maximum $1/4$ on the positive axis and a strictly positive minimum $c_*$ on $[e^{-D_0},e^{D_0}]$. Binomial concentration thus gives $c_*n/2\le |A|\le n/3$ and $|B|\ge n/2$ with high probability. Since $q^2/g^r=n/\lambda$, (9) holds also in this case with the smaller lower constant below. Only edges to previously used frontiers have been queried, so the same final freshness and backwards recovery properties hold.

For both cases use (9) with
$
 \alpha=\min\{e^{-D_0}/6,c_* e^{-D_0}/2\},\qquad \beta=5e^{D_0}.
$
These are absolute constants; in (9) for the thinned case we have merely decreased the lower one. In Sections 5 and 6 we use only the final size bounds (9), $|B|\ge n/2$, $r\le R$, $g^r\le q$, and the exposure and definability properties established above.

## 5. Independent tests in the fresh graph

Condition on the record at the end of Section 4 with the final size bounds just proved. The edges inside $B$, those from $A$ to $B$, and those from the test markers to $A$ are independent and untouched. Expose them in that order.

For $x\in B$, let $S_x$ be its closed radius-$r$ ball in the graph induced by $B$. With high probability, simultaneously for distinct $x,y\in B$,
$$
 |S_x|\le2g^r,\qquad
 |S_x\setminus S_y|\ge 2^{-R-1}g^r .
 \tag{10}
$$
For $r=0$ the sets are singletons. Otherwise expose breadth-first searches separately for the purpose of estimating failure probabilities, starting from every one- or two-element root set. For either root count $a=1,2$ and $g_B=|B|p$, the ball at step $j\le r$ has size $(1+o(1))a g_B^j$ simultaneously. Indeed, if the current frontier has size $f=(1+o(1))a g_B^{j-1}$, the next frontier is binomial on the undiscovered vertices with probability $1-(1-p)^f$. Through step $r$, $pf=O(g^r/n)=O(n^{-\epsilon})$ by (6), and $O(g^r)=o(n)$ vertices have been discovered. Thus the mean is $(1+o(1))a g_B^j$. A relative error $n^{-\epsilon/4}$ from that mean has failure probability at most $2\exp(-\Omega(n^{\epsilon/2}))$, since $g_B\ge n^\epsilon/2$. Induction through at most $R$ steps and a union bound over the searches prove the assertion; earlier layers are negligible compared to the last. The two-root ball is $S_x\cup S_y$. Subtracting the one-root estimate for $y$ and using $g_B\ge g/2$ gives (10).

Now let
$$
 C_x=\{z\in A:\ z\text{ has a neighbor in }S_x\}.
$$
For each fixed $x,y$ the tests of membership of distinct $z\in A$ are independent when the edges from $A$ to $B$ are exposed. A vertex $z$ belongs to $C_x$ with probability at most $2g^r/q$. It belongs to $C_x\setminus C_y$ with probability
$$
 (1-p)^{|S_y|}\bigl(1-(1-p)^{|S_x\setminus S_y|}\bigr)
 \ \ge\ c_0\,g^r/q,
 \quad
 c_0=e^{-4}\frac{1-e^{-2}}{2}\,2^{-R-1}.
$$
Here $p\le1/2$, $g^r/q\le1$, and $1-e^{-w}\ge (1-e^{-2})w/2$ for $0\le w\le2$. Thus by (9) the means are respectively at most $2\beta q$ and at least $c_1 q$, where $c_1=\alpha c_0$. With probability $1-o(1)$, simultaneously for all distinct $x,y\in B$,
$$
 |C_x|\le4\beta q,\qquad |C_x\setminus C_y|\ge c_1q/2 .
 \tag{11}
$$
Indeed the respective binomial tail bounds are $\exp(-2\beta q/3)$ and $\exp(-c_1q/8)$. We may and do take $M=100/c_1$ in the split between Sections 2 and 3, so $q>ML$ suffices for the union bound.

Finally, for every test marker $w$ use the bit
$$
 P_w(x)={\bf1}\{\text{some }z\in C_x\text{ is adjacent to }w\}.
$$
For a fixed ordered pair $x,y$, the probability, conditional on the record so far with (11), of bits $1,0$ is
$$
 (1-p)^{|C_y|}\bigl(1-(1-p)^{|C_x\setminus C_y|}\bigr)
 \ge e^{-8\beta}(1-e^{-c_1/2})=:c_2>0.
$$
The markers use independent edge sets, so $K_\epsilon=5/c_2$ suffices to separate all pairs with high probability. The sets $S_x$ use paths of length at most $r$ within $B$, and the predicates $C_x$ and $P_w(x)$ require only a bounded number of additional nested quantifiers since $r\le R$. Consequently all vertices of $B$ now have singleton labels of depth $O_\epsilon(L)$ relative to the named markers.

## 6. Recovering the exposed layers

First, all vertices of $A$ have distinct neighborhoods in $B$ with high probability. Conditional only on the construction record of Section 4 with these final size bounds, the failure bound is $n^2 e^{-g/2}$ as in Section 2. Intersect this high-probability event with those in Section 5; no conditional independence after the tests is asserted. This labels $A$ using $B$.

For each $1\le t<i$, taking $U_t$ to be the union of the two frontiers in the unthinned case, just before step $t+1$ in Section 4, the edges from $U_t$ to $V_{t+1}$ are untouched. On a history with preceding size bounds, $|V_{t+1}|\ge n/2$. Thus the conditional probability of two vertices in $U_t$ having identical neighborhoods in $V_{t+1}$ is at most $n^2 e^{-g/2}$. Summing these bounds over the $O(L)$ steps gives $o(1)$, since $g\ge n^\epsilon$. This estimate is made **before** those edges are used in forming any later layer.

On the simultaneous good event, work backwards from $U_{i-1}$ down to $U_1$. At step $t$ all vertices of
$$
 V_{t+1}=A\cup B\cup \bigcup_{t<j<i}U_j
$$
are already labelled. The neighborhood test of Section 1 therefore labels $U_t$ with at most one more level of quantifier nesting. After at most $i-1=O(L)$ additional levels every nonmarker is identified. Markers, including discarded or unused ones, are named and have equality labels.

The total number of markers and the maximum label depth are both $O_\epsilon(L)$. Equation (1) now proves the theorem. All failure estimates are uniform in the indicated ranges: in Section 2 the constant $M$ is fixed once $\epsilon$ is fixed, and in Sections 3–6 we use only $q>M\log n$ and $np\ge n^\epsilon$ besides $p\le1/2$. In particular, changing between the two ranges arbitrarily with $n$ does not change the conclusion. $\square$

## Context and references

1. J. H. Kim, O. Pikhurko, J. Spencer and O. Verbitsky, [*How complex are random graphs in first order logic?*](https://doi.org/10.1002/rsa.20049), Random Structures & Algorithms **26** (2005), 119–145, [§7, Conjecture 23, p. 144](https://pikhurko.github.io/E/KimPikhurkoSpencerVerbitsky05rsa.pdf#page=26). The [2004 preprint](https://arxiv.org/abs/math/0401247) lists it as Conjecture 24. The fixed-$p$ results there give much sharper estimates in that special case.
2. O. Pikhurko and O. Verbitsky, [*Logical complexity of graphs: a survey*](https://arxiv.org/abs/1003.4865), Contemporary Mathematics **558** (2011), 129–180, [§8, p. 175](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=47). Its parameter $\delta$ is $1-\epsilon$ here.
3. T. Bohman, A. Frieze, T. Łuczak, O. Pikhurko, C. Smyth, J. Spencer and O. Verbitsky, [*First-order definability of trees and sparse random graphs*](https://doi.org/10.1017/S0963548306008376), Combinatorics, Probability and Computing **16** (2007), 375–400. The constant-average-degree regime is different from the one treated here.
4. T. Hershko and M. Zhukovskii, [*First order distinguishability of sparse random graphs*](https://arxiv.org/abs/2405.09146). Distinguishing two independent samples is different from defining one sample against **every** nonisomorphic graph, as required here.

The [rational-exponent companion](RATIONAL-DEPTH.md) proves the stronger iterated-logarithmic bound with at most three quantifier alternations.
