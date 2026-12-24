# Iterated-logarithmic first-order depth at every rational exponent

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Kim, Pikhurko, Spencer and Verbitsky proved the chain below for exponent $1/4$ and explicitly proposed its extension to every rational exponent in $(0,1)$, immediately before [Theorem 20, §6, p. 138](https://pikhurko.github.io/E/KimPikhurkoSpencerVerbitsky05rsa.pdf#page=20). This is separate from their logarithmic upper-bound conjecture for arbitrary polynomial average degree.

For a simple graph $G$, $D(G)$ is the least quantifier depth of a first-order sentence defining $G$ up to isomorphism among all finite graphs. The language has adjacency $E$ and equality, with no counting, names or order. Write $D_3(G)$ for the minimum subject to at most **three alternations** along any chain of nested quantifiers in negation normal form, not a three-variable restriction. Write $\log^*$ for the base-two iterated logarithm down to 1 and $\ln$ for the natural logarithm.

**Theorem.** For every fixed rational $0<\alpha<1$, with probability tending to one for $G\sim G(n,n^{-\alpha})$,
$$
 \log^* n-\log^*\log^* n-1
 \ \le\ D(G)\ \le\ D_3(G)\ \le\ \log^* n+O_\alpha(1).
 \tag{1}
$$

The upper bound uses a constant number of parameters. A path with a prescribed number of marker tests at each step implements two different scales: sparse links of probability comparable to $n^{-1/b}$ and tests of probability bounded away from 0 and 1, where $\alpha=a/b$ in lowest terms. This permits pair witnesses and then a programmable directed graph on two small seed sets. Positive codes label those sets with only one additional level of depth per round. Two rounds of taking uniquely witnessed pairs suffice to produce far more than $\ln n$ labelled test sources. Their tests distinguish the remaining vertices.

There are two safeguards in this construction. The paths used in the formulas are **not** required to avoid the paths from other sources. Exclusive parts of the endpoint sets are used only in the probability estimates; this avoids extra quantifier alternations. And the choices of sources are made before exposing the edges of the next operation, not by conditioning on successful tests using those edges.

## 1. Logical conventions and the lower bound

A positive label will mean a formula with one vertex variable and the named parameters free, in negation normal form with nested quantifiers of shape $\exists^*\forall^*$ on each branch. The label must single out its intended vertex in $G$; no promise about other graphs is assumed. The class of such formulas is closed under conjunction, disjunction and existential quantification. In particular any Boolean combination of purely existential formulas can be used, by pushing the signs down to atoms. All paths and edge tests below are built out of $E$ and equality.

Suppose $k$ parameters and positive labels of depth at most $d$ distinguish every vertex. Existentially quantify the parameters. Require each label to be realized, every vertex to satisfy some label, no vertex to have two different labels, no label to have two realizations, and each pair of labels to obey the specified edge or nonedge. For example coverage is $\forall x\,\bigvee_u L_u(x)$; an edge specification is
$$
 \forall x\,\forall y\,
 \bigl(\neg L_u(x)\lor\neg L_v(y)\lor E(x,y)\bigr).
$$
All the label occurrences in the disjointness and uniqueness conditions can likewise be negative. Thus after expanding the labels the paths of nested quantifiers have shape $\exists^*\forall^*\exists^*\forall^*$: positive labels under coverage have the last two blocks available, and negative labels begin with universal quantifiers. Depth is at most $k+d+2$. The requirements force an isomorphism, regardless of the choice of parameters in another model.

For the lower bound let $T(0)=1$, $T(j+1)=2^{T(j)}$. In a nonempty graph there are at most $2^{k^2}$ atomic diagrams of an ordered $k$-tuple: each unordered index pair has at most three possibilities (equal, adjacent, distinct nonadjacent). Descending one tuple coordinate at a time, replace a tuple by the set of types of its one-element extensions, starting with these diagrams. Atomic information on the shorter tuple is retained since there is an extension and its diagram restricts to that of the tuple. Induction on formulas shows that the resulting empty-tuple type determines all sentences of depth at most $k$. For large $k$, $k^2\le2^k$, so there are at most $T(k+\log^* k+2)$ such types. With
$$
 k=\log^*n-\log^*\log^*n-2
$$
this is at most $T(\log^* n)\le 2^n$. At most one isomorphism class per type can be defined at depth $k$. But each particular isomorphism class has probability at most
$$
 n!(1-p)^{\binom n2}\le \exp\bigl(-\Omega(n^{2-\alpha})\bigr),
 \qquad p=n^{-\alpha},
$$
using $p\le1/2$ eventually and $\alpha<1$. A union bound proves the first inequality of (1). This part does not require rationality.

## 2. Two calibrated path lengths

Fix coprime integers $1\le a<b$ with $\alpha=a/b$. Put
$$
 Q=n^{1/b},\qquad q=Q^a=1/p.
$$
For $1\le j<a$ let $d_j$ be the residue of $jb$ in $\{1,\ldots,a-1\}$. Put $d_0=0$ and $d_a=a$. For $1\le j\le a$ set
$$
 \beta_j=\frac{d_{j-1}+b-a-d_j}{a}.
$$
These are nonnegative integers. Before the last step this is reduction modulo $a$ of a nonnegative integer. At the last step the integer being reduced is a positive multiple of $a$, and we keep residue $a$ instead of zero. In particular
$$
 Q^{d_{j-1}}n p^{1+\beta_j}=Q^{d_j}.
 \tag{2}
$$
Call $a$ the dense length. The sparse length is the unique $j<a$ with $d_j=a-1$ if $a>1$, and is zero if $a=1$. The last step of either path always starts at an exponent strictly below $a$. The arithmetic in (2) and the existence of the two lengths are where the fixed rational exponent is used.

A path from a source $x$ takes an ordinary graph edge at step $j$ and requires the new vertex to be adjacent also to $\beta_j$ designated markers for that step. We will use step markers distinct from the path vertices and sources, with fresh blocks at different steps. Only constantly many are needed. By (2) the dense length gives about $q$ endpoints per source and the sparse length about $q/Q$. We next give the constructions and error estimates justifying these claims.

## 3. Obtaining fresh, definable linear-size sets

For any fixed number of later operations we can supply sufficiently many disjoint sets of size $\Theta(n)$ by formulas of constant depth that are Boolean combinations of purely existential formulas, with a constant number of parameters. Conditional on the preliminary record, all edges among vertices of their common residual domain are still independent Bernoulli-$p$. This includes both edges within and edges between these sets.

Choose a fixed number $h$ of starting vertices and the step markers of Section 2, all distinct and fixed before revealing edges. All of these vertices are called preliminary markers. From each start $u$ let $P_j(u)$ be the set of endpoints of **simple** paths of length $j$ following the rule of Section 2. All vertices after the start must be nonmarkers. These sets use purely existential tests of constant depth, since simplicity and all required edges are quantifier-free on a proposed path. Each step uses its own block of markers, common to all starts. Counting paths by independence of their required distinct edges gives
$$
 \mathbb E|P_j(u)|\le n^j p^{j+\sum_{\ell=1}^j\beta_\ell}=Q^{d_j}.
 \tag{3}
$$

We justify the matching lower estimates by a subexploration used **only for analysis**. Start with disjoint frontiers, one singleton per start. At each step take candidates outside all markers and all earlier frontiers. Retain a candidate for start $u$ if it hits the current frontier of $u$, misses all the other current frontiers, and passes the new marker tests. The new frontiers are disjoint subsets of the corresponding raw path sets. For this subexploration, reveal only the edges from the current frontiers and the new markers to the available candidates. Conditioned on the record, those edges are fresh: all earlier queries had an endpoint already removed or a previously used marker. If the current sizes are $f_u$, the chance for a candidate to be retained for $u$ is
$$
 p^{\beta_j}\bigl(1-(1-p)^{f_u}\bigr)(1-p)^{\sum_{v\ne u} f_v}.
$$
The choices are independent across candidates. Given preceding sizes $(1+o(1))Q^{d_{j-1}}$, the total predecessor size times $p$ is $O(1/Q)$, and there are $(1-o(1))n$ candidates. Thus the mean for $u$ is $(1+o(1))Q^{d_j}$ by (2). Every positive-step nominal size is at least $Q$, so Chernoff bounds and induction over constantly many steps give the stated estimates simultaneously, with probability tending to one.

The expected size of each such frontier is consequently at least $(1-o(1))Q^{d_j}$. Subtracting from (3) and applying Markov's inequality, the number of extra raw endpoints is $o(Q^{d_j})$ with high probability. Hence each $P_a(u)$ has size $(1+o(1))q$, with only $o(q)$ vertices lying in any other terminal set or an earlier raw layer. All earlier raw layers together have size $O(q/Q)$, or are empty when $a=1$.

For the actual construction use **raw** paths. Set $U_j$ to be the nonmarkers first reached at step $j$ from any start. Before forming $U_j$, expose edges from the preceding first-appearance layer to the as yet unreached nonmarkers, as well as any remaining edges internal to the already reached vertices and the required edges from preliminary markers. At step 1 the starting vertices serve instead of the preceding layer. This computes the raw paths: every next-to-last vertex belongs to the already reached set or is a start. One can equivalently expose all edges incident to the preliminary markers at the outset and then all as yet unknown edges incident to each new layer when it is used. **Before** exposing edges from a layer $U_j$ to the still unreached vertices, those edges are independent Bernoulli-$p$, conditional on the record that determined $U_j$. All queries used to form $U_j$ have had at least one endpoint among the markers or the earlier layers.

Let $V$ be the remaining nonmarkers after step $a$. Classify each $x\in V$ by the $h$ bits
$$
 \exists z\;(P_a(u)(z)\land E(x,z)),
$$
one per start $u$. Reveal the edges from $U_a$ to $V$ for this purpose. All $2^h$ patterns have $\Theta(n)$ vertices with high probability. To see this, all but $o(n)$ vertices of $V$ have no neighbor in any earlier raw layer: the maximum degree is $O(np)$ with high probability by Chernoff bounds and the earlier layers have size $O(q/Q)$. The number of vertices of $V$ with such a neighbor is already known before the last exposure; we use the degree bound only to bound the probability that this known number is large. On the other vertices of $V$ the bits depend just on the final fresh edges. Each pattern has probability bounded below by a positive constant: require no edges to the shared part and to all negative-bit sets and at least one edge to each positive-bit set's exclusive part, of size $(1+o(1))q$. These are independent tests on disjoint edge sets, with total set size $O(q)$. The outcomes for distinct vertices of $V$ are conditionally independent, giving the result by concentration.

Membership in $V$, in each $U_j$ and in each pattern class is a Boolean combination of purely existential formulas. Choosing $h$ large enough supplies any prescribed constant number of linear-size classes. We call them reservoirs. Reserve one extra class for the constantly many separate step markers, sources and other named parameters used in the subsequent operations, choosing distinct vertices there as needed using just the record so far. We do not need any order predicate to make those choices: the names are existentially quantified in the final sentence. All edges inside $V$ are still independent. We need not include every pattern class in the construction; **all** of $V$ will be labelled in Section 8.

## 4. Private endpoints in fresh layers

Take a collection $X$ of at most $(\ln n)^C$ sources for fixed $C$, chosen by the previous record. For a path of either length, use one fresh reservoir per step, all distinct and disjoint from $X$. Require the path's vertex at step $j$ to be in its assigned reservoir of size $N_j=\Theta(n)$ and to pass the $\beta_j$ step-marker tests. Use fresh markers for each step, outside the reservoirs and the sources. The only required independence is that all edges from the sources to the first reservoir, between consecutive reservoirs and from the step markers to their own reservoirs are unexposed. We will allocate disjoint new blocks each time so this holds.

Write $F_j(x)$ for the full endpoint set at step $j$, with $F_0(x)=\{x\}$. Membership is given by the path formula with positive reservoir predicates, so is of shape $\exists^*\forall^*$ and constant depth, **without any test of membership of other sources**. In particular $X$ need not have a single formula defining it. Write
$$
 f_j=\prod_{\ell=1}^j N_\ell p^{1+\beta_\ell}=\Theta(Q^{d_j}),\qquad f_0=1 .
$$
Here and below the size constants can be fixed uniformly once positive lower bounds on the reservoir proportions are fixed.

With high conditional probability simultaneously for all steps and sources,
$$
 |F_j(x)|=(1+O(Q^{-1/4}))f_j,\qquad
 |F_j(x)\setminus I_j(x)|=O(Q^{-1/4}) f_j ,
 \tag{4}
$$
where $I_j(x)$ consists of endpoints in $F_j(x)$ belonging to no other $F_j(y)$ at that step. Moreover each vertex belongs to at most a constant $K=K(a,b)$ of the endpoint sets at a given step.

For the proof, expose the fresh edge block for one step at a time. Given the preceding endpoint sets, a candidate vertex is reached from $x$ with probability
$$
 p^{\beta_j}\bigl(1-(1-p)^{|F_{j-1}(x)|}\bigr).
$$
A lower bound for being exclusive to $x$ is
$$
 p^{\beta_j}\bigl(1-(1-p)^{|I_{j-1}(x)|}\bigr)
 (1-p)^{|\bigcup_{y\ne x}F_{j-1}(y)|}.
$$
Indeed, the event in this product uses disjoint neighbor sets. The total preceding size times $p$ is $O((\ln n)^C/Q)$ by the preceding estimates and $d_{j-1}\le a-1$. Thus the upper and lower means after multiplication by $N_j$ are both $(1+O(Q^{-1/4})) f_j$. At both bounds the counts are binomial across candidate vertices. Relative errors $Q^{-1/4}$ have failure probability $\exp(-\Omega(Q^{1/2}))$, since $f_j=\Omega(Q)$. This proves (4) by induction over the fixed number of steps. For multiplicity, any candidate has probability at most $O(((\ln n)^C/Q)^{b+2})$ of hitting $b+2$ distinct vertices of the preceding union, by the binomial factorial moment bound. A union bound over at most $n=Q^b$ candidates and the fixed steps suffices. Thus multiplicity grows by a factor at most $b+1$ per step, so $K=(b+1)^a$ suffices. For length zero all assertions hold directly.

Write $F(x)$ for the final sets. Sparse paths have $|F(x)|=\Theta(q/Q)$, dense paths $|F(x)|=\Theta(q)$. A link from $x$ to a target $z$ outside the path blocks is the test
$$
 R(x,z)\ \equiv\ \exists u\,(u\in F(x)\land E(u,z)).
 \tag{5}
$$
For length zero this means just $E(x,z)$. It is a positive formula of constant depth independent of the source labels. The edges to the target reservoir must be fresh when used.

## 5. A pair-witness operation

Let $X_0,X_1$ be disjoint polylogarithmic source sets, of sizes $m_0,m_1$ tending to infinity. Use two separate applications of the sparse construction of Section 4, with disjoint endpoint domains for the two sides. This disjointness holds even for zero-length paths, since the sources on opposite sides are disjoint. Denote the links by $R_0,R_1$.

Select a target set $T$ of size $\Theta(Q^2)$ as follows. In a fresh linear-size target reservoir require a link from each of $b-2$ fixed extra sources, using separate sparse paths on disjoint fresh blocks, disjoint also from the constructions for $X_0,X_1$. For $b=2$ take the whole reservoir. Conditioned on the good endpoint sizes, a target passes each such test independently with probability $\Theta(1/Q)$. This follows from $p|F|=\Theta(1/Q)$. The choices for distinct targets are independent. The assertion on $|T|$ follows by binomial concentration since $n/Q^{b-2}=Q^2$. Membership in $T$ is positive of constant depth. The edges from $T$ to the two sides' endpoint sets have not been exposed.

For $x\in X_0,y\in X_1$ call a vertex $z\in T$ a witness of $(x,y)$ if $R_0(x,z)\land R_1(y,z)$. We claim that, with high probability:

1. No vertex witnesses more than one pair.
2. There are $O(m_0m_1)$ witnessing vertices altogether and $\Omega(m_0m_1)$ pairs having exactly one witness.
3. For events depending on the array of witness counts we may use independent Poisson variables of means bounded between two fixed positive constants, up to $o(1)$ error in event probabilities, conditionally on the endpoint sets and $T$ satisfying the preceding bounds.

Here is the verification, including collisions. A clean witness for $(x,y)$ has an edge to each of their two exclusive endpoint sets and no edges to any endpoint outside these two sets. The probability $\pi_{xy}$ of this category for a particular $z$ is between $c/Q^2$ and $C'/Q^2$. This uses (4), independence across the two sides, and the fact that $p$ times the total endpoint size is $O((m_0+m_1)/Q)=o(1)$. Clean categories are disjoint. A target witnessing some pair but not clean must on at least one side hit a shared endpoint or at least two distinct endpoints, and it must also hit the opposite side. On side $j$ the first two probabilities are bounded by
$$
 O(m_j Q^{-1-1/4})\quad\text{and}\quad O(m_j^2/Q^2)
$$
by (4) and the binomial pair bound. The other side is independent and is hit with probability $O(m_{1-j}/Q)$. A union bound over $O(Q^2)$ targets makes the total probability of any such dirty witness $o(1)$.

For the clean categories, each target independently chooses at most one with total probability $\pi=\sum\pi_{xy}=O(m_0m_1/Q^2)$. Replace the number chosen at each target by a Poisson variable of mean $\pi$, distributing its outcomes among the categories in the same proportions. The error in total variation per target is $O(\pi^2)$ by comparing the masses at 0, 1 and above. The resulting aggregate category counts are independent Poisson variables of means $|T|\pi_{xy}$ by Poisson splitting, and the total error is $O(|T|\pi^2)=o(1)$. This proves 1 and 3. Assertion 2 follows from the concentration of the total and of the number of singleton categories in this independent model. In particular, if all sources have individual positive labels of depth $d$, every singleton witness has one of depth at most $\max(d,O_\alpha(1))+2$, using
$$
 z\in T\ \land\
 \exists x\,\exists y\,
 \bigl(L_x^{\rm src}(x)\land L_y^{\rm src}(y)
       \land R_0(x,z)\land R_1(y,z)\bigr).
 \tag{6}
$$
Here the two source labels stand for the particular pair being used. There is **no** uniqueness quantifier in (6). The probabilistic property is why this positive description suffices.

## 6. Seeds and a programmable directed graph

We use only a fixed number of the operations just described, so choose the number of reservoirs in Section 3 accordingly. All new path layers and target reservoirs are allocated disjointly; the only outputs reused as inputs are explicitly indicated. The sink of the construction will be a fresh linear-size reservoir $B$ reserved for Section 8, incident to no query inside $V$ until then.

Let $m=\lfloor(\ln n)^{1/3}\rfloor$. Construct two disjoint seed sets $X_0,X_1$ of size $m$. For each, use a single fixed source and a dense path in private layers to obtain a set $F$ of size $\Theta(q)$. In a fresh linear-size reservoir look for a vertex $w$ with exactly $m$ neighbors in $F$. The choices for successive vertices are independent conditional on $F$, and each has probability at least
$$
 \binom{|F|}{m}p^m(1-p)^{|F|-m}
 \ \ge\ \exp(-O(m\ln m))=n^{-o(1)}.
$$
This uses $|F|p=\Theta(1)$ and $m=o(q)$. With high probability such a vertex exists. Name one as a parameter and set $X_j=F\cap N(w)$. This is a positive constant-depth set predicate; the size test was only to choose $w$, not part of the formula. Neither preliminary seed selection nor the subsequent procedures need any hypothesis on the edges induced by the two seed sets.

Perform the pair-witness operation twice on $X_0,X_1$, using disjoint fresh blocks, with target sets $T_0,T_1$. Use $T_j$ for directed pairs from $X_j$ to $X_{1-j}$, interchanging the sides in (5) as appropriate. The two arrays have the independent Poisson description of Section 5 with total error $o(1)$: one may first expose all sparse endpoint sets and target memberships and then the two independent blocks of link edges. Call a directed pair available if it has exactly one witness. In the independent model these are independent Bernoulli events with probabilities bounded below by a fixed $\delta>0$. Also let $X'_j\subset T_j$ be the set of singleton witnesses. Each $|X'_j|=\Theta(m^2)$ with high probability, and $X'_0,X'_1$ are disjoint.

We can program **any** desired subgraph of the available directed pairs using one more parameter. Let $Z$ be the set of all witnessing vertices in both target sets, including witnesses of nonsingleton categories. By Section 5, $|Z|=O(m^2)=o(\ln n)$ and each of its vertices represents just one directed pair with high probability. Use $Z$ as a collection of sources in a fresh dense construction. With high probability each $z\in Z$ has $\Theta(q)$ endpoints exclusive to it, and the whole union has size $O(q|Z|)$. For a vertex $w$ in a fresh reservoir the bit $R(z,w)$ in (5) can realize any prescribed string on $Z$ with probability at least $\exp(-O(|Z|))$. Indeed require no edges from $w$ to shared endpoints, then the exclusive tests are independent and each bit value has probability bounded below by a positive constant. The initial no-edge event costs at most an exponential factor of the indicated order, since $p=1/q$. The trials for the different $w$ are independent. Since there are $\Theta(n)$ trials and at most $2^{|Z|}$ strings, all strings are realized with high probability.

Select the string equal to 1 precisely on the unique witnesses of the desired arcs, and name a realizing vertex $w_*$. Define $J(x,y)$ by the disjunction over $j=0,1$ of the following positive tests: $x\in X_j$, $y\in X_{1-j}$, and there is a $z\in T_j$ linked to $x,y$ in the appropriate pair operation with $R(z,w_*)$. This is a constant-depth $\exists^*\forall^*$ formula. It gives exactly the chosen directed graph. In particular there is no need to test membership in $Z$ or $X'_j$ in this formula. The dense paths at each source are the raw paths from that source alone.

## 7. Positive coding in $\log^* n+O(1)$ depth

We justify the choice of directed graph in Section 6. Work first with the independent available arcs between the two $m$-sets, each of probability at least $\delta$. Let $c>0$ be a sufficiently small constant, for instance $c=\delta/16$. If a vertex has at least $\delta t/2$ available outneighbors in a preceding set of size $t$, then for all large $t$ it can select at least $2^{ct}$ distinct nonempty subsets of these neighbors, all of the **same prescribed size** $\lfloor\delta t/4\rfloor$. This follows by taking that many elements from any $\lfloor\delta t/2\rfloor$ of the neighbors and using the central binomial coefficient bound.

Begin with a fixed sufficiently large constant $t_0$ vertices on each side as level zero and name them as parameters. Put $H=\lceil C_0\ln m\rceil$ with $C_0$ a sufficiently large constant. While the current level has size $t<H$ on each side, choose a next level of size
$$
 t'=\min\{H,\lfloor 2^{ct}\rfloor\}
$$
on each side from unassigned vertices with at least $\delta t/2$ available arcs to the opposite current level. Only at this step expose such arcs, from unassigned vertices to the current level. They are fresh even after previous successful or failed vertex choices, because earlier tests had their targets in strictly earlier levels. By Chernoff bounds every candidate succeeds with probability at least $1-\exp(-\delta t/8)\ge3/4$, independently for the candidates, by increasing $t_0$. With high probability there are enough vertices at every step: the sizes increase by at least one up to $H$, so only $O(H^2)=o(m)$ vertices have been assigned before the last step, and the failure probability per step is $\exp(-\Omega(m))$. At a level of size $H$ bring in **all** remaining vertices in a final level. The same tail bound and a union bound over $2m$ vertices show all have enough available arcs, and $2^{cH}\ge m$ for large $C_0$.

For each new level on each side, choose a distinct subset as above for each new vertex, greedily: the number of possibilities for each is at least the number of new vertices. Keep just the arcs of that vertex to its chosen subset. Keep no other arcs, in particular none out of level zero. This whole procedure succeeds with high probability in the independent model and so, by the total variation bound in Section 5, in the actual availability graph. Use the programming of Section 6 for this choice.

The number of rounds is at most $\log^* m+O(1)$. Indeed one can fix $A$ large so that $\lfloor2^{cAz}\rfloor\ge A\,2^z$ for $z\ge1$, and start with $t_0\ge A$. Until the cap is reached the sizes then dominate $A$ times the base-two tower starting at 1. The capped and final rounds add at most a constant.

Level zero has equality labels. For a new vertex on side $j$ with chosen subset $S$ of the preceding opposite level, use
$$
 L(x)=(x\in X_j)\ \land\
 \bigwedge_{y\in S}\exists u\,\bigl(L_y(u)\land J(x,u)\bigr).
 \tag{7}
$$
No negative occurrences of previous labels are needed. Only this level sends any arcs to the preceding level, and the chosen subsets are distinct with equal cardinalities. Thus requiring all arcs of its own nonempty code singles out the intended vertex. Formula (7) increases depth by at most **one** above the maximum of the previous depth and a fixed constant: the labels are in separate conjuncts, not nested in one another or substituted into a quantifier inside $J$. Every label remains positive. This gives depth at most $\log^* n+O_\alpha(1)$ for all seed labels.

## 8. Amplification and final identification

By (6) the sources in $X'_0,X'_1$ now have individual positive labels. Perform one more pair-witness operation, on those two sets, with fresh blocks. It gives a set $W$ of singleton witnesses of size $\Theta(m^4)$ with high probability, again labelled individually by (6). In particular $|W|/\ln n\to\infty$. The two applications of (6) have increased the label depth by at most four above a fixed floor. No new parameter per witness has been used.

Take a fresh dense construction with sources $W$, and let $F(w)$ be its endpoint sets. Use the still unexposed edges to the final reservoir $B$. For distinct $x,y\in B$, each $w$ has probability bounded below by a fixed $\gamma>0$ to give
$$
 R(w,x)\quad\text{and}\quad\neg R(w,y).
 \tag{8}
$$
Indeed $|F(w)|=\Theta(q)$ and the two vertices use disjoint sets of edges. For a fixed ordered pair $x,y$, each queried independent edge occurs in at most $K$ of the tests by the multiplicity bound in Section 4. Thus the probability that none of the events (8) occurs is at most
$$
 (1-\gamma)^{|W|/K}.
$$
For completeness, if nonnegative functions $f_i$ of independent coordinates each depend on a set of coordinates and every coordinate occurs in at most $K$ such sets, then $\mathbb E\prod f_i\le\prod(\mathbb E f_i^K)^{1/K}$. Integrate one coordinate at a time, applying Hölder with exponent $K$ to its at most $K$ dependent factors and padding by ones. Replace each affected factor by the $K$th root of its conditional $K$th moment in this coordinate and iterate. Apply this inequality to the failure indicators. The bound is $o(n^{-2})$, and a union bound gives separation in **both directed senses** for all pairs. The probability calculation conditions only on the constructions up through $F(w)$, not on any of the final test outcomes.

For $x\in B$ take the predicate of $B$ and conjoin
$$
 \exists u\,\bigl(L_w(u)\land R(u,z)\bigr)
$$
in the label variable $z$, for each source $w$ whose bit at $x$ is one. By (8) this labels $x$ using positive tests only. Again the depth cost is one above the maximum of the input label depth and a constant.

Every two distinct vertices of $V\setminus B$ also have neighborhoods in $B$ incomparable under inclusion, with high probability. Conditional just on the preliminary record defining $V$ and its reservoirs, the failure probability is at most
$$
 n^2(1-p(1-p))^{|B|}=o(1)
$$
since $|B|=\Theta(n)$ and $np=n^{1-\alpha}$. Intersect this high-probability event with the events already proved; independence from later choices is not required. Thus each remaining vertex of $V$ is labelled within $V\setminus B$ by its **positive** adjacencies to the labelled vertices of $B$. Specifically use the predicate of $V\setminus B$ and, for each such neighbor $y$, the test $\exists u\,(L_y(u)\land E(z,u))$. The set predicate is still a Boolean combination of purely existential formulas by Section 3.

Finally recover the preliminary layers $U_a,U_{a-1},\ldots,U_1$ backwards. Just before revealing the edges from a layer $U_j$ to the unreached nonmarkers, that latter set consists of $V$ and all later layers, not yet individually classified. With high probability its size is at least $n/2$ throughout by (3) and $q=o(n)$. On any such history the chance of any ordered pair in $U_j$ lacking a distinguishing positive adjacency into the unreached set is at most $n^2(1-p(1-p))^{n/2}=o(1)$, by the exposure rule of Section 3. This estimate is made before subsequent layers or patterns are determined. Sum over the fixed number of steps. Since those later vertices have already been labelled in the backwards construction, the same positive adjacency tests give labels within $U_j$ at a cost of one further depth level per layer. Preliminary markers have equality labels.

All operations after the preliminary exposure used separate fresh reservoirs for their path layers, target sets and test banks. The named parameters consist only of the preliminary and step markers, constantly many special sources, the two vertices choosing the seeds, the level-zero vertices and the programming vertex. Their total number is bounded in terms of $\alpha$. Every raw path predicate expands into an existential block asserting adjacency and the appropriate marker and reservoir conditions. The latter are Boolean combinations of preliminary existential tests. Thereafter we used only positive combinations and existential quantification, with previous labels placed in parallel as in (6) and (7). Thus the hypotheses of Section 1 hold with $d\le\log^* n+O_\alpha(1)$ and constantly many parameters. This proves the upper bound in (1). $\square$

## Context and references

* J. H. Kim, O. Pikhurko, J. Spencer and O. Verbitsky, [*How complex are random graphs in first order logic?*](https://doi.org/10.1002/rsa.20049), Random Structures & Algorithms **26** (2005), 119–145. See the [paragraph preceding Theorem 20 and the theorem itself, §6, p. 138](https://pikhurko.github.io/E/KimPikhurkoSpencerVerbitsky05rsa.pdf#page=20), and the [2004 preprint, §6](https://arxiv.org/abs/math/0401247). The lower-bound type count and the broad strategy of using a small programmable set to identify many more vertices are due to that work. The publication's sharper alternation and depth statement is the one treated here.
* O. Pikhurko and O. Verbitsky, [*Logical complexity of graphs: a survey*](https://arxiv.org/abs/1003.4865), Contemporary Mathematics **558** (2011), 129–180, [§6, Theorem 6.15 and preceding paragraph](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=36).

The argument uses polynomial separation at every intermediate path scale and an exact integer match at the terminal scales in (2). It does not assert an iterated-logarithmic bound for fixed irrational exponents or a uniform additive constant as the denominator grows.
