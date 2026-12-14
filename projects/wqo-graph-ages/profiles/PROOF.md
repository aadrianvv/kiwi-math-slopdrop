# Well-quasi-ordered graph ages with superexponential profiles and nearly linear clique-width

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r245.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## 1. Statement and scope

For a hereditary class $\mathcal C$ of finite simple graphs let $p_{\mathcal C}(n)$ denote its **unlabelled** profile, the number of $n$-vertex members up to isomorphism. Let $w_{\mathcal C}(n)$ be the maximum clique-width of an $n$-vertex member. The order on graphs throughout is induced-subgraph embeddability. We do not allow vertex labels as part of that order.

**Theorem.** For every function $\eta:\mathbb N\to(0,\infty)$ tending to zero, there is a single countable graph whose age $\mathcal C$ is well-quasi-ordered and satisfies
$$
 p_{\mathcal C}(n)\ \ge\ n^{\eta(n)n},
 \qquad
 w_{\mathcal C}(n)\ \ge\ \eta(n)n
$$
for all sufficiently large $n$. In fact at least $n^{\eta(n)n}$ isomorphism types at size $n$ meet this width bound. The same age has
$$
 p_{\mathcal C}(n)=n^{o(n)},\qquad w_{\mathcal C}(n)=o(n).
$$

Taking $\eta(n)\ge 1/\sqrt{\log n}$ for large $n$ gives a negative answer to Pouzet and Zaguia [PZ, Problem 5], already for one undirected binary relation and even for an age. The hypothesis there is ordinary wqo of a hereditary class. The separate 2003 question with stability under wqo labellings, mentioned just after that problem, must not be confused with it: Duron, Mählmann and Toruńczyk [DMT] give an exponential upper bound for hereditary **2-wqo** graph classes.

For Lozin, Razgon and Zamaraev [LRZ, Question 3] the theorem gives a sharp **uniform bound** conclusion. Even allowing a class-dependent constant, there is no single sublinear upper bound valid for every hereditary wqo class. Indeed, given $f(n)\ge1$ with $f(n)=o(n)$, take $\eta(n)\ge\sqrt{f(n)/n}$. The trivial universal linear upper bound uses one label per vertex. This does **not** decide whether some individual wqo class has linear maximum width along a subsequence.

The construction refines the power cliques of [LRZ]. As in their argument, long factors give comparisons by recurrence, and bounded factors can be grouped for a Higman argument. The new freedom is to split each level into arbitrarily many distinct periodically assigned letters. At each scale a finite but very large list of matchings can be encoded, without losing the bounded-factor comparison. The counting and width arguments below control what is lost when the underlying path and all letters are forgotten.

## 2. The graph and well-quasi-ordering

For each $i\ge1$ put $d_i=2^{i+1}$. Choose strictly increasing positive integer thresholds $N_i$ such that, for every $n\ge N_i$,
$$
 n\ge (4d_i)^2,\qquad
 \eta(n)+(\log n)^{-1/2}\le 10^{-8}/d_i.
 \tag{1}
$$
All logs are natural. Such thresholds exist, with no monotonicity assumption on $\eta$.

The vertices are the positive integers. The odd positions receive two private letters alternately. For $i\ge1$, the positions of exact 2-adic valuation $i$ are
$$
 2^i+d_i j,\qquad j=0,1,\ldots .
$$
Give this level its own disjoint finite alphabet of $N_{i+1}$ letters. In order of $j$, write a periodic word containing **every** word of length at most $N_{i+1}$ on its alphabet as a factor. For instance repeat the concatenation of all length-$N_{i+1}$ words. Denote the resulting letter at position $x$ by $a(x)$.

Make two distinct positions adjacent exactly when they are consecutive or have the same letter. No other relations or labels are kept. Equal letters are at distance at least four in the natural order. Let $\mathcal C$ be the age of this graph, namely all finite induced restrictions up to isomorphism.

For each position $x$ there is a positive period $q_x$ with $a(x+tq_x)=a(x)$ for all integers $t\ge0$. Use 4 on odd positions, and $d_i$ times the word period on level $i$. Consequently every fixed finite interval of letters recurs with bounded gaps: translate by multiples of a common multiple of its finitely many periods. In particular every sufficiently long interval contains a translated copy of **any given fixed** finite restriction, by applying this to its whole span.

In an infinite sequence of finite restrictions, choose one actual finite vertex set representing each. Split each set into its maximal nonempty runs of consecutive positions. Empty restrictions cause no difficulty. If the longest run is unbounded along the sequence, the first restriction embeds in some later one by the preceding paragraph.

Otherwise all run lengths are at most $b$. Fix $k\ge1$ with $2^k>b$. Call the letters on levels $i\ge k$ high and the rest low. There are only finitely many low letters. Since high positions are multiples of $2^k$, each run has at most one high position. The **type** of a run is its complete word of low letters in order, with a placeholder at the high position if present. There are finitely many types.

Record each finite restriction by the following two objects:

* the finite multiset of types of its runs containing no high position;
* for each distinct high letter actually present, form the nonempty finite multiset of types of all runs containing that letter. Record the resulting finite multiset of these multisets, forgetting the names of high letters.

Compare multisets by injections on occurrences taking each entry to a greater or equal entry, starting with equality on types. Finite multisets over a wqo are wqo, by listing their entries and applying Higman's lemma. Two applications and finite products yield a comparison from an earlier record to a later one.

This comparison maps distinct source high letters injectively to distinct **actual** target high letters. Within each matched group it injects runs into distinct actual runs of exactly the same type, all with the group's one target letter. The runs without high positions have a separate injection. Map corresponding runs position by position. Consecutiveness is preserved and reflected, since distinct maximal runs are separated by at least one unused position. Equality of letters is preserved and reflected both within and across runs, since all low letters are recorded literally and the map of high letters is injective and disjoint from the low alphabet. This is an induced embedding. No realization of hypothetical types or independence between different levels is being assumed. Thus $\mathcal C$ is wqo.

## 3. Matchings with many crossings

We use the following elementary fact, setting $\delta=10^{-4}$.

**Lemma.** For every sufficiently large $m$, at least half of all perfect matchings on $[2m]$ have the following property. For every bipartition into sides of size at least $2m/3$ each, either at least $\delta m$ matching edges cross, or at least $\delta m$ consecutive pairs of $[2m]$ cross.

**Proof.** The number of subsets with at most $\delta m$ transitions in their membership string is at most
$$
 2\sum_{j\le\delta m}\binom{2m-1}j
 \le 2(1+10^{-3})^{2m}1000^{\delta m}.
$$
Fix such a cut with sides $A,B$ of the required sizes. In a uniform perfect matching, expose the partner of any still-unmatched vertex of $A$ at each of $t=\lfloor m/10\rfloor$ steps. There are always unmatched vertices of $A$, and the conditional probability of a partner in $B$ is at least $1/5$, since at least $2m/3-t$ of $B$ are still unmatched and there are at most $2m$ choices. If $Z$ counts crossing pairs exposed, iteration gives $\mathbb E[2^{-Z}]\le(9/10)^t$. The probability of at most $\delta m$ crossing edges in the whole matching is at most $2^{\delta m}(9/10)^t$. Multiplication by the displayed bound gives $o(1)$: the exponential rate is at most $0.002+\delta\log(2000)+0.1\log(0.9)<0$. This proves the lemma. $\square$

## 4. Width and counting with the order forgotten

Fix $N_i\le n<N_{i+1}$ and write $d=d_i$, $m=\lfloor n/(2d)\rfloor$. We have $m\ge n/(4d)\ge\sqrt n$. Choose any matching with the property of the lemma. Take an interval of $n$ consecutive positions starting at a level-$i$ position, so that its first $2m$ occurrences of level $i$ spell a word realizing the matching: two of these positions have the same letter exactly when matched. This is possible since $2m\le N_{i+1}$ and the alphabet suffices. The $2m$ marked sites, at offsets $0,d,\ldots,(2m-1)d$, induce precisely the matching. Their designation is only used in the proof.

### 4.1. Clique-width

Any construction of the graph by a clique-width expression with $q$ labels has a subexpression whose vertices contain between $2m/3$ and $4m/3$ marked sites. In the rooted expression tree start at the root and descend into a child with more than $4m/3$ such sites as long as possible; at the stopping node a binary disjoint union has a child in the asserted range. The vertices $A$ of that child and the remaining vertices $B$ define a cut. Vertices of $A$ with the same label at that point must have identical final neighbourhoods in $B$, since subsequent operations cannot distinguish them. In particular if across the cut there is an identity submatrix of order $s$ in the adjacency matrix, then $q\ge s$.

Apply the lemma to the induced cut of the marked sites. If at least $\delta m$ matching pairs cross, they already give an identity submatrix. Otherwise there are at least $\delta m$ intervals between successive marked sites with endpoints on opposite sides. In each, take a crossing path edge. The selected edges are distinct because the intervening intervals have disjoint edge sets. Thin by keeping a largest residue class of their left endpoints modulo 3; now endpoints of different retained edges cannot be consecutive. Write each retained edge as $xy$ with $x\in A$ and $y\in B$. The two letters differ. Randomly colour the letters independently red or blue with equal probability. Some colouring retains at least one quarter of the edges with $a(x)$ red and $a(y)$ blue. Among these there are no cross-edges other than the selected pairs: neither path adjacency nor equality of letters can supply one. Thus
$$
 q\ \ge\ \delta m/12\ \ge\ \delta n/(48d)\ \ge\ \eta(n)n.
$$
This works regardless of the extra cliques on all other levels.

### 4.2. Unlabelled count

Distinct matchings give distinct graphs **in interval order**, as can be read off from the fixed offsets. To bound how many such ordered graphs a single unlabelled graph can account for, observe that every path edge lies in no triangle. Indeed a common neighbour of consecutive positions would require equal letters at distance one or two, or a triangle in a path. Also, in the graph of edges in no triangle, each vertex has degree at most three: besides its at most two path neighbours, it has at most one such clique neighbour, since letters occurring three or more times give cliques of triangles.

Hence every admissible interval order is an oriented spanning path of a fixed graph of maximum degree at most three, which has at most $n3^{n-1}$ such orders. Each order gives just one ordered adjacency matrix. There are $(2m-1)!!\ge m!$ perfect matchings. Thus the number of isomorphism types meeting our width bound is at least
$$
 \frac{m!}{2n3^{n-1}}.
$$
Its logarithm is at least $m\log m-m-\log(2n)-n\log 3$, hence at least
$$
 \frac{n\log n}{8d}-4n\ \ge\ \eta(n)n\log n
$$
for sufficiently large $n$ by (1). This establishes both lower bounds. The same count times $n!$ is a lower bound for the number of **labelled** graphs meeting the width bound: assign $[n]$ bijectively to each of the ordered graphs, noting that at most $n3^{n-1}$ of the resulting assignments and ordered graphs can yield any one labelled graph.

## 5. Upper bounds within this construction

Fix $k\ge1$ and put $D=2^k$. As before, high positions are multiples of $D$, and there are a fixed finite number $L_k$ of low letters. Call runs of length at least $D$ long. They contain altogether at most $2n/D$ high positions: a run of length $\ell\ge D$ has at most $1+\ell/D\le2\ell/D$. Call high letters used in long runs **active**. All short runs have at most one high position.

For the unlabelled count, list long runs, then short runs with no high position, then the other short runs grouped by their one high letter. Within records keep each low letter, placeholders for high positions, and delimiters for runs and groups. There are at most $C_k^n$ choices for these data for a constant $C_k$, since the alphabet is fixed and the total record length is $O(n)$. Give active letters distinct identifiers in $[n]$. Append the identifier for each long-run high position and once for each short-run group using an active letter, flagging these groups in the record. This uses at most $4n/D$ identifiers with repetitions. Other short-run groups represent mutually distinct new letters. The record reconstructs the graph up to isomorphism; only within-run consecutive pairs and equality of letters are needed. Hence
$$
 p_{\mathcal C}(n)\le C_k^n n^{4n/D}.
$$

For the width, reserve one label per low and active letter. Process all the runs in the same order, using one further reusable letter label for the current group of short runs with a nonactive high letter. Construct each run in order with temporary labels for the previous and the new vertex. Connect the new vertex to all already settled vertices of its own letter and to the previous vertex of the run if present. Settle that previous vertex into its letter label, retaining just the new vertex as previous. At a run end settle its last vertex, so no path edge is added between runs. After finishing a nonactive high-letter group, move its reusable label into an inert label never used for joins. This constructs exactly the graph with at most $L_k+2n/D+4$ labels.

As $k$ is arbitrary, these two estimates give $p_{\mathcal C}(n)=n^{o(n)}$ and $w_{\mathcal C}(n)=o(n)$. They are bounds for the constructed ages, not assertions about all wqo graph classes. $\square$

## References

* [PZ] M. Pouzet and I. Zaguia, [Hereditary classes of ordered sets of width at most two](https://arxiv.org/pdf/2112.02633v2#page=3), pp. 3–4, definition of the profile and Problem 5.
* [LRZ] V. Lozin, I. Razgon and V. Zamaraev, [Well-quasi-ordering versus clique-width](https://doi.org/10.1016/j.jctb.2017.09.012), J. Combin. Theory Ser. B **130** (2018), 1–18, Sections 2, 4 and 5, especially [Question 3](https://wrap.warwick.ac.uk/id/eprint/93088/7/WRAP-well-quasi-ordering-versus-clique-width-Lozin-2017.pdf#page=15). See also [the earlier version](https://arxiv.org/pdf/1503.00571#page=5), Lemmas 6–10 and Theorem 3.
* [DMT] J. Duron, N. Mählmann and S. Toruńczyk, [Hereditary 2-WQO Graph Classes Have Bounded Clique-Width](https://arxiv.org/pdf/2607.10939#page=2), Theorem 1.3 and discussion following it.
