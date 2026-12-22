# Bounded merge-width, bounded flip-width and translinearity

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r399.md). This is not peer review or formal verification.

Research draft. Proposed proofs of [Bonamy–Geniet, Conjecture 1.7](https://arxiv.org/pdf/2504.08266#page=5) and [Dreier–Toruńczyk, Conjecture 1.17](https://arxiv.org/pdf/2502.18065#page=12). The latter includes [Toruńczyk, Conjecture 11.4](https://arxiv.org/pdf/2302.00352#page=49). No external verification is claimed.

## 1. Result and prior work

All graphs are finite, undirected and simple. Use first-order transductions in the sense of Dreier–Toruńczyk: arbitrarily expand by the fixed finite list of unary predicates, use a fixed binary first-order formula for adjacency (symmetrizing and deleting loops), and take an induced subgraph. A transducible class need only be **contained** in the outputs. There is no definability restriction on the choice of unary predicates. The input class need not be hereditary.

**Theorem.** For a graph class $\mathcal C$ the following are equivalent:

1. $\mathcal C$ has bounded merge-width.
2. $\mathcal C$ has bounded flip-width.
3. $\mathcal C$ belongs to the dense analogue of bounded expansion: every weakly sparse class transducible from $\mathcal C$ has bounded expansion.
4. $\mathcal C$ is translinear: every class transducible from $\mathcal C$ has linear neighbourhood complexity.

In (1) and (2) the bound can depend on the radius: for **each fixed** $r$ the corresponding radius-$r$ width is bounded throughout the class. Weak sparsity means exclusion of some $K_{t,t}$ as a subgraph. In (4), each transduced class has its own constant $a$ bounding by $a|X|$ the number of different $N(v)\cap X$ for every graph of the class and every nonempty vertex set $X$ in that graph. This does not concern one common constant over all formulas.

The main contribution proposed here is **(4) implies (1)**. As recalled in Dreier and Toruńczyk [at Conjecture 1.17](https://arxiv.org/pdf/2502.18065#page=12), (1) implies (2) implies (3). Also (1) implies (4) by their [Corollary 1.13](https://arxiv.org/pdf/2502.18065#page=9) and Bonamy–Geniet [Theorem 1.5](https://arxiv.org/pdf/2504.08266#page=4).

**Credit for the bridge.** Julien Duron's [22 April 2026 seminar abstract](https://tcs.uj.edu.pl/nauka/seminaria/informatyka-teoretyczna/-/journal_content/com_liferay_journal_content_web_portlet_JournalContentPortlet_INSTANCE_QGbn6ERN0gnV/758204/28633181) describes translinear classes, and his [18 May 2026 seminar announcement](https://www.fi.muni.cz/dfseminar/spring26.html.en) announces a characterization of the dense analogue by linear neighbourhood complexity. We claim no priority for (3) implies (4). To make the proof of the three-way width conjecture independent of the availability of a written proof of that implication, §7 gives a short argument.

The main framework comes from Dreier, Mählmann, Pilipczuk and Toruńczyk, [*Monadically Dependent Graph Classes Have Almost Bounded Merge-Width*](https://arxiv.org/abs/2611.06804), abbreviated **DMPT**. In particular we use their higher types, damping strategy and analysis of neighbourhood mismatch, and the partition-width conversion of Drabik et al. In [DMPT §9, Theorem 9.2](https://arxiv.org/pdf/2611.06804#page=37), translinearity gives a polylogarithmic width bound. There are two losses there: the alternation bound in predamping, and a union of logarithmically many sets to enforce nesting.

We replace the alternation argument by an **online separation bound**. A pair of rows agreeing on all current probes but far apart on the refined partition is split by probing a small sample of its disagreements. To count the steps, build a *static*, post hoc partition on the final columns. Record the probes as edges on its parts. The two endpoints of each edge have a small separator in the graph of **later** edges. This bounds the entire process, including when the columns themselves are revealed adaptively. We use the bound to run all levels of predamping simultaneously, propagating every change down to the finer levels. This removes the second loss as well.

## 2. The partition formulation

Here and below the empty graph may be omitted. Put $T_1(A)=T_1(G,A)$: each vertex of $A$ is a singleton, and the rest are partitioned by their open neighbourhoods in $A$. Obtain $T_{j+1}(A)$ by refining $T_j(A)$ according to two bits for each part $P$ of $T_j(A)$: is the vertex $v$ complete to $P\setminus\{v\}$ and is it anticomplete to $P\setminus\{v\}$? The bits are both true for the empty remainder. This is [DMPT’s formal definition, §5](https://arxiv.org/pdf/2611.06804#page=19). These partitions refine as $A$ grows: the assertion for $T_1$ is immediate, and each bit on a part is the conjunction of the corresponding bits on its finer pieces. Use [DMPT, Corollary B.2](https://arxiv.org/pdf/2611.06804#page=43): under (4), for each fixed $j$, $|T_j(A)|=O_{\mathcal C,j}(|A|)$ for $A\ne\varnothing$.

For a partition $P$, a $P$-flip chooses for every unordered pair of parts, including a repeated part, whether to complement adjacency between them. The radius-$r$ flip ball about $u$ is the intersection of the ordinary closed radius-$r$ balls over all $P$-flips. A partition sequence goes from singletons to the one-part partition by coarsening. Its radius-$r$ width is at most $k$ if each radius-$r$ flip ball for a partition of the sequence meets at most $k$ parts of the **preceding** partition, at each transition. It suffices to exhibit even one suitable flip at each transition.

A merge sequence additionally has increasing sets of resolved vertex pairs; at any step, between any two parts (possibly equal), the unresolved distinct pairs have uniform adjacency. In its width test, use ordinary balls in the graph of the new resolved pairs (all pairs resolved so far), still counting parts of the preceding partition. By [Drabik–Dumas–Geniet–Nowakowski–Pilipczuk–Toruńczyk, Theorem 5.1](https://arxiv.org/pdf/2602.23867#page=14), also [DMPT, Theorem 3.5](https://arxiv.org/pdf/2611.06804#page=16), bounded radius-$(6r+1)$ partition width implies bounded radius-$r$ merge-width: the bound from partition width $k$ is $k\pi_G(k)$ with $\pi_G$ the shatter bound. For constant $k$ this is bounded even trivially. Thus it suffices to obtain constant partition width at each fixed radius.

## 3. Static clusters on an arbitrary column set

Fix $a\ge1$ an integer with $|T_1(Y)|\le a|Y|$ on every nonempty $Y$. This includes the cost of making the points of $Y$ singletons. Let $d\ge1$ bound the VC dimension of the open neighbourhoods; it exists since $2^h\le ah$ when $h\ge1$ points are shattered. Throughout we use ordinary binary rows $N(v)$, without a separate self symbol, unless the attachment tests in $T_j$ are specified.

Here is a weighted projection estimate. For any family $\mathcal F$ of distinct rows on $N$ columns of VC dimension at most $d$, choose a uniform $m$-subset of the columns, $0\le m<N$. Group rows by agreement there, and in each group choose a uniform representative. Then
$$
\mathbb E\sum_{F\in\mathcal F}|F\triangle\operatorname{rep}(F)|
 \le \frac{2d(N-m)}{m+1}|\mathcal F|. \tag{1}
$$

For clarity, the unit-distance graph of a VC-$d$ family has at most $d|\mathcal F|$ edges (Haussler–Littlestone–Warmuth; see also [Dreier et al., Lemma 8](https://arxiv.org/pdf/2607.10941#page=6)). Indeed split at one coordinate into two projected families. Edges off that coordinate are bounded by the sum for their union and intersection; the intersection has dimension at most $d-1$, and its order counts exactly the edges at that coordinate. Induct on the number of columns, with edgeless dimension zero. With integer weights on the rows and each edge weighted by the smaller endpoint weight, sum over the positive integer weight thresholds to get the same bound with total row weight.

To prove (1), choose one more uniform column outside the sample. If it splits a group into sizes $b,c$, this column contributes $2bc/(b+c)\le2\min(b,c)$ to the expected sum of errors. Equivalently, expose the $(m+1)$-set first, giving each distinct trace weight equal to its multiplicity, and drop a uniform column from it. Each nontrivial split is an edge of the unit-distance graph on these traces and occurs at exactly one drop. The weighted bound and multiplication by $N-m$ prove (1).

**Static lemma.** For each integer $q\ge2$, put
$$
k=\lceil128da q^2\rceil.
$$
On any $X\subseteq V(G)$ of size $N\ge4q$ there is a partition $\mathcal B$ of **all** vertices with:

* at most $2aN/q$ parts;
* $|(N(u)\triangle N(v))\cap X|\le2k^2$ for vertices of the same part;
* each $x\in X$ has nonconstant adjacency on at most $2a$ parts.

Apply (1) to the distinct traces on $X$, with $m=\lfloor N/(4q)\rfloor$. Fix a sample and representatives with total error at most $8daqN$. Denote by $e(F)$ the distance to the representative. In each sample group, distinguish all rows with $e(F)>k$ from one another, by adding at most their number of columns (split a nonsingleton class until all are separated). Also add $k+1$ distinct error positions for every row with $e(F)>k^2$. The extra cost is at most
$$
8daqN\left(\frac1k+\frac{k+1}{k^2}\right).
$$
Together with the sample this uses at most $N/q$ columns. Any two rows still agreeing in the same group are identical or both have error at most $k^2$: two different rows of error above $k$ have been distinguished, and a row of error at most $k$ cannot match all the extra error positions of one above $k^2$.

Call the chosen columns $B$. While some $x\in X$ has nonconstant adjacency on more than $2a$ parts of $T_1(B)$, add it to $B$. Such an $x$ is not in $B$ and adding it splits every such part. The number of additions is at most half the final $|B|$ by $|T_1(B)|\le a|B|$. Hence the final $\mathcal B=T_1(B)$ has the required size and crossing bound, and the diameter bound survives refinement. Notice that this closure uses $T_1(B)$, **not** the partition over a larger set of prescribed vertices. $\square$


## 4. An online separation lemma

Use the constants of §3. Put
$$
D=8k^2,\qquad w=\left\lceil \log_2(2(aD)^2)\right\rceil,\qquad
\kappa=2aw+2 .
$$
Suppose a sequence of events takes place on columns in a set $X$ of size $N\ge4q$. At event $t$ rows $u_t,v_t$ disagree on a set $Z_t$ of $D$ such columns. Select $W_t\subseteq Z_t$, $|W_t|\le w$, so that

* **every** pair of rows of the whole graph differing on at least $D/2$ columns of $Z_t$ differs somewhere on $W_t$.

This is possible using only the current $Z_t$: take $w$ independent samples with replacement. At most $(aD)^2$ pairs of traces have to be handled and the failure probability for each relevant pair is at most $2^{-w}$. We require of the sequence only that
$$
 u_s,\ v_s \text{ agree throughout }W_t\quad\text{whenever }s>t. \tag{2}
$$
Then the number of events is at most $4\kappa aN/q$. In particular, the number of columns selected, even with repetition across events, is at most $4\kappa awN/q$. There is **no** need to know $X$ in advance; one can reveal columns adaptively and take $X$ to be the final set.

**Proof.** Apply the static lemma to the final $X$. Associate to each event the undirected edge joining the two parts $C_t,E_t$ of $\mathcal B$ containing its rows. For **any** $u\in C_t,v\in E_t$, their disagreement count on $Z_t$ is at least $D-4k^2=D/2$, by the two diameter bounds. Consequently, the sets of traces of these parts on $W_t$ are disjoint. This rules out a loop, and (2) rules out repetitions of the edge.

In the graph of edges *strictly later* than $t$, delete every part **other than the two endpoints** on which any column of $W_t$ is nonconstant. At most $2aw=\kappa-2$ vertices are deleted. The endpoints are now disconnected. Indeed, each edge on a surviving path would have actual representatives agreeing on $W_t$, by (2). The representatives at each internal vertex of a simple path have the same trace on $W_t$ by constancy there. This would give a common trace at the endpoints. Constancy at an endpoint was neither asserted nor needed.

Thus the simple graph of all the events has no $\kappa$-vertex-connected subgraph. Otherwise take the earliest edge of that subgraph. After those deletions the subgraph is still at least 2-connected, so there is an alternative path avoiding that edge, necessarily a path of later edges.

For the elementary density bound, a graph without such a subgraph has at most $2\kappa n'$ edges on $n'$ vertices. In fact, were there a counterexample, take a subgraph of minimum order $s\ge2\kappa$ with more than $2\kappa(s-\kappa)$ edges. The starting graph qualifies since smaller orders satisfy the bound trivially. Equality $s=2\kappa$ is impossible by simplicity, so the minimum degree is greater than $2\kappa$ by vertex deletion. A separating set of fewer than $\kappa$ vertices would give two proper induced sides covering all edges, overlapping just in the separator, each of size at least $2\kappa$ by the degree bound. Summing the two minimality bounds gives fewer than $2\kappa(s-\kappa)$ edges, a contradiction. This is the usual elementary Mader argument. Applying it with $n'=|\mathcal B|\le2aN/q$ proves the lemma. $\square$

**Stress test of the cut.** Here is a small local model of the suffix argument, not a choice of the large global constants. Take eight initial columns and rows $p_j=1^j0^{8-j}$ for $0\le j\le8$. In order, take parts
$$
 L=\{p_0,p_1\},\quad C_i=\{p_{i-1},p_i\}\ (1\le i\le8),\quad R=\{p_7,p_8\}
$$
using separate copies. For each consecutive pair of parts in this list append a private block of eight columns that are all zero up to its cut and all one after it. These are legitimate bipartite adjacency data; the columns themselves may be singleton parts. The first event joins $L$ to $R$ via $p_0,p_8$ on the initial columns. Use all eight as probes. Thereafter take every consecutive pair using rows agreeing on the initial block and probe all eight columns of its own cut. The later rows agree also on every other private block across their particular edge. Thus (2) holds with local diameter one, yet the later edges form an entire path between the first endpoints, **both** endpoints are nonconstant on some probes, and no initial column is nonconstant on more than two parts. The correct cut deletes the mixed internal parts $C_i$, never the endpoints. A claim that the suffix alone disconnects the endpoints, or that a single representative suffices at a mixed internal part, would be unwarranted.

## 5. Simultaneous maintenance of nested sets

Assume (4). Fix the desired partition radius $r\ge1$, and take an integer $b\ge1$ with $|T_{r+1}(A)|\le b|A|$ on all nonempty $A$, as in §2. Set $H=32b$. Choose an integer $q\ge2$ large enough that
$$
 \frac{2ab}{q}+\frac{4\kappa abw}{q}\le\frac18. \tag{3}
$$
This is possible since $w,\kappa=O_{a,d}(\log q)$.

Fix an arbitrary order of the vertices. For a partition $R$ let
$$
 h_R(u,v)=|\{P\in R:P\cap(N(u)\triangle N(v))\ne\varnothing\}|.
$$
This is a pseudometric by the triangle inequality on each binary restriction. Say $u$ crosses $P$ if adjacency to $u$ is nonconstant on $P$; this is ordinary open adjacency, even on a part containing $u$.

For $n=|V|\ge1$ use $m=1+\lceil\log_2 n\rceil$ and initialize
$$
 V=B_0\supseteq B_1\supseteq\cdots\supseteq B_m,\qquad B_1=\cdots=B_m=\varnothing.
$$
At a level $i\in\{1,\ldots,m\}$ write $A=B_{i-1}$ and $S=B_i$. When $|A|<4q$ do nothing at this level. Otherwise put $R=T_{r+1}(A)$ and let $X$ be the least representatives of the parts of $R$. Apply the first applicable rule at the chosen level:

1. If any row crosses more than $H$ parts of $R$, add such a row to $S$.
2. If there is a row $u$ with $h_R(u,s)>2k^2+2H$ for all $s\in S$, add it to $S$.
3. If $u,v$ in the same part of $T_1(S)$ have $h_R(u,v)>D+2H$, there are at least $D$ parts of $R$ on which they disagree everywhere: each row crosses at most $H$ parts. Use the least representatives of $D$ such parts for $Z_t$, select $W_t$ as in §4, and add $W_t$ to $S$.

For **each** rule propagate every added vertex to $B_{i-1},\ldots,B_1$ as well, taking unions, with $B_0$ always fixed. Recompute after each step. Continue choosing any applicable level until no rule applies anywhere. The first row cannot belong to $A$, since $R$ refines $T_1(A)$. The second is not in $S$. In the third rule the rows agree on $S$, so $Z_t$ is disjoint from $S$ and the probe set is nonempty. Thus a step always enlarges its own set strictly. There are at most $mn$ steps; nestedness and monotonicity in time are preserved without any deletion.

Let $h_i$ count the vertices added **at** level $i$ by its own rules, excluding propagation from higher indices. We claim, with final sizes on the right,
$$
 h_i\le |B_{i-1}|/4. \tag{4}
$$
If the final $|A|$ is less than $4q$ this is clear. Otherwise, throughout the process at this fixed level, the successive $R$ refine one another, including after propagations. Every old least representative remains the least element of one of the pieces. Thus all the column sets used are contained in the final $X$ of size $N$, where $|A|\le N\le b|A|$.

* A step of rule 1 adds the row to $A$ as well, splitting each crossed part of $R$, since the new partition refines both $R$ and the new $T_1(A)$. (At level 1 no such step is possible.) Charge these splits to growth of $|R|$. Rule 1 costs at most $N/H$ vertices.
* The rows added by rule 2 are pairwise at distance greater than $2k^2$ in ordinary Hamming distance on the final $X$. At the later of two such insertions the earlier row is still in $S$, and together they cross at most $2H$ current parts by priority of rule 1. Every differing part outside these crossings gives a disagreement at its least representative, retained to the end. The static lemma on final $X$ bounds this cost by $2aN/q$.
* Each event of rule 3 takes place on the current representatives. Every later such pair at this level agrees on every earlier probe, since probes stay in $S$. This remains true under **all** interleavings and propagations from other levels. The online lemma on the final $X$ bounds this cost by $4\kappa awN/q$.

Now (3) and $N/H\le|A|/32$ prove (4). Since
$$
 |B_i|\le\sum_{j=i}^m h_j,
$$
backward induction gives $|B_i|\le |B_{i-1}|/2$ for every $i\ge1$. Indeed, using the already proved halving at all indices greater than $i$, the displayed sum is at most $(|B_{i-1}|+2|B_i|)/4$ by (4). In particular $B_m=\varnothing$ as required.

**Stress test of propagation.** To test the bookkeeping, take 52 vertices including $a_1,\ldots,a_{13},b_1,\ldots,b_4,x,x',y_1,z_1,\ldots,y_4,z_4$. Give each $b_j$ neighbours $y_j,z_j$ and join $x$ to the four $y_j$, $x'$ to the four $z_j$, with no other edges. Consider a history of distinct additions: 13 vertices $a_i$ at level 1, four $b_j$ at level 2, then $x$ at level 3. This is a test of the propagation and size inequalities, not of the large cutoffs for rule eligibility. Before $x$ is inserted, both $B_1$ and $B_2$ contain the $b_j$ and the paired rows $y_j,z_j$ are indistinguishable in every $T_\ell(B_1)$ and $T_\ell(B_2)$ by an automorphism fixing these sets pointwise. The four pairs belong to four different parts. Propagating $x$ splits all four parts simultaneously at both levels even for $\ell=1$. Old least representatives remain in the new sample on their own sides, but a formerly absent witness can appear, so previously finished levels really must be rechecked. The sizes $52,18,5,1$ are consistent with (4) for own costs $13,4,1$; charging all propagations as own costs would already fail at level 1.

## 6. Bounding the width

Use the final nested sets. At a transition $T_1(A)$ to $Q=T_1(S)$ let $R=T_{r+1}(A)$ as above. If $|A|<4q$, there are already at most $\max(1,4aq)$ parts to count. Otherwise, for each part $U\in Q$, choose a vertex $v\in U$, then $s_U\in S$ with $h_R(v,s_U)\le2k^2+2H$ by termination of rule 2. Rule 3 and the triangle inequality give
$$
 h_R(u,s_U)\le M:= D+2k^2+4H \qquad(u\in U).
$$
The open neighbourhood of $s_U$ is a union of parts of $Q$. Predict the entire row of every $u\in U$ by $N(s_U)$. This is a binary prediction on $Q\times Q$, for now possibly asymmetric, differing from each actual row on at most $M$ parts of $R$.

We recall the arguments of DMPT Lemmas 7.2 and 8.1. Choose one representative per $R$-part. Wherever the predictions on $U,U'$ in opposite directions differ, replace both by the majority actual adjacency among the pairs of representatives between $U$ and $U'$, with either tie choice. For fixed $U$ and each target $U'$ where the prediction from $U$ changed, at least half the pairs previously disagreed. Averaging the previous mismatch counts over the representatives in $U$ therefore shows that the changed targets together contain at most $2M$ parts of $R$. Total mismatch is now at most $3M$ parts per vertex.

Flip the pairs of $Q$-parts with symmetric prediction one. In the resulting graph $J$ every vertex has neighbours in at most $3M$ parts of $R$; no loops are needed. For $1\le j\le r$, each part of $T_{j+1}(A)$ has closed $J$-neighbourhood meeting at most $3M+1$ parts of $T_j(A)$. Indeed, outside its own parent part, each part it touches by an edge must be touched by **every** vertex of the source part. This holds because the original attachment category is the same for these vertices, and the flip is constant on the pair of parent parts. So a single row controls all such targets since $R$ refines $T_j(A)$. Starting with the part of a vertex in $T_{r+1}(A)$ and iterating proves that each radius-$r$ ball in $J$ meets at most $(3M+1)^r$ parts of $T_1(A)$.

Thus the sequence $T_1(B_0),\ldots,T_1(B_m)$ from singletons to one part has bounded radius-$r$ width. Repeated consecutive partitions can be suppressed. Section 2 now proves (4) implies (1). The construction of the partition sequence is even polynomial-time for fixed bounds and radius: the static partition is needed only for analysis, and the search for probes on a $D$-set is bounded-size enumeration with polynomial trace tests. This does not assume an oracle for recognizing translinearity.

## 7. A self-contained bridge from the dense analogue

For completeness we prove (3) implies (4), subject to the priority note in §1. Our profile–defect decomposition is related to the auxiliary graphs of [Sylvester–Zamaraev–Zhukovskii, §1.2](https://arxiv.org/pdf/2611.15299#page=8), who study linear neighbourhood complexity for **small hereditary classes**, a different hypothesis. Here the sparse graphs are controlled by transduction rather than by labelled counting.

Assume (3) and fix any transduced class. All further transductions used below can be composed into the original one, by substitution and relativization to a marked domain. In particular the hypothesis still applies. No such transduction can yield all bipartite graphs, since these include the weakly sparse class of all 1-subdivisions of graphs. The latter excludes $K_{3,3}$ but has all cliques as depth-one minors and hence unbounded expansion. It follows also that open neighbourhoods in our fixed transduced class have bounded VC dimension, say at most $d\ge1$. Indeed on a shattered set one can mark witnesses with exact projected neighbourhood equal to each desired pair, then join precisely the pairs witnessed by marked vertices.

We record two consequences. First, any **fixed** first-order incidence relation, with unary marks allowed, has just $O_t(n)$ different traces of size at most $t$ on any $n\ge1$ marked columns, for each fixed $t$. Mark the rows of such traces. Form a graph on the columns by joining two if they occur in a common marked trace. This is a transduction. The class of these graphs must be weakly sparse. Otherwise take two disjoint sets of $s$ columns with all cross pairs joined, and fix one witnessing row per cross pair. Choose independently $h$ columns uniformly on each side, with $h$ fixed and $s$ sufficiently large. For $t\ge2$ the expected number of retained cross pairs whose witness includes a third retained column is at most
$$
 h^2(t-2)(h-1)/(s-1).
$$
Indeed condition on retaining both endpoints and take a union bound over the other columns of the trace. Thus one can retain the two $h$-sets with every pair witnessed alone on their union. Independently marking witnesses there would transduce all bipartite graphs; the formula only checks sides and the existence of a marked common witness. For $t<2$ the column graph has no edges. Consequently (3) gives bounded expansion and in particular bounded degeneracy for these column graphs. Every trace considered is a clique; a degeneracy ordering bounds their number by a constant times $n$ including the empty trace.

Second, suppose a set of marked records has two keys per record, with equality of each key first-order testable between records by fixed formulas using auxiliary unary marks. Write $P,E$ for the numbers of different first and second keys. Then the number of distinct realized pairs of keys is at most
$$
 C(P+E) . \tag{5}
$$
Here $C$ depends only on the transduced class and the fixed tests, **not** on the meaning or sizes of the keys. Choose one representing record per first key and one per second key. First consider disjoint physical subsets of representatives on the two sides, marked separately. Join representatives exactly when a marked record has their two keys, using a separate witness predicate. Every subgraph can be produced by the same transduction, as witnesses for different edges are distinct and their marks can be chosen independently of all key tests and side predicates. Hence this class of bipartite graphs has bounded biclique size, or all bipartite graphs would be transducible. As above, it has bounded degeneracy, giving a linear edge bound. To remove disjointness, put the physical records independently on two sides by fair coins, retaining a representative for each role only if assigned its side. Pairs with different physical representatives survive with probability $1/4$. Pairs with identical representatives number at most $\min(P,E)$ and are charged separately. This proves (5) without any copying operation.

Let $m(n)$ be the maximum number of different open traces on $n$ columns, allowing zero if there is no such choice, and set $m(0)\le1$ by the same rule. Consider a family of all distinct traces on $n\ge1$ columns $X$ in one graph, retaining one physical record per trace. Fix an integer $\ell>1$ to be chosen. Use (1) with sample size $\lfloor n/\ell\rfloor$, giving total error at most $2d\ell$ times the family size for some sample $S$ and choice of group representatives. Mark those representatives. At least half the records have error at most $4d\ell$; mark these good records separately.

The first key of a good record is its **profile**, the trace on $S$. The second is its **defect**, the symmetric difference on $X$ from the representative for that profile. These two keys together recover the full trace on $X$. Both equality tests have fixed formulas independent of $\ell$: profile equality is agreement on all marked sample columns, and membership of a column in a defect is disagreement with the marked group representative of the same profile, restricted to $X$. Compare defects by quantifying over $X$. Neither test uses the predicate selecting which records witness edges in (5). In particular no test must count to $4d\ell$. The number of profiles is at most $m(\lfloor n/\ell\rfloor)$; by the first consequence, applied to the definable defect incidence, the number of good defects is at most $C_\ell n$.

Apply (5), with its constant $C$ independent of $\ell$, to obtain
$$
 m(n)\le 2C\big(m(\lfloor n/\ell\rfloor)+C_\ell n\big).
$$
Choosing $\ell>4C$ proves $m(n)=O(n)$ by induction, absorbing the finitely many $n<\ell$ in the constant. This holds for every fixed transduced class, as required. $\square$

## Reviewed companion from the December campaign

Cold-read checked global hideout corollary: minimal X with |Y|>α|X| distinct traces forces distance >α between X columns; after any ℓ-flip, low-ball vertices have ≤ℓ2^t neighbors in Y, so at most one per flip part. Apply incumbent R399 fixed transduction from source to unbounded trace complexity, Toruńczyk Gaifman flip transfer with fixed quantifier rank yields uniform radius and k-dependent exception bound. Reverse via original hideout lower width lemma. Distinct from exact fixed-r diagonal Question 11.3. See [torunczyk-global-hideout-characterization](supporting/torunczyk-global-hideout-characterization.md).
