# Two-colour well-quasi-ordering without heredity

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This argument uses [G] and the monadic-dependence input specified below.

## 1. Statement

Consider arbitrary families of finite simple undirected graphs under induced subgraph embeddings. A family is **2-wqo** if all its graphs with arbitrary red/blue vertex colourings are well-quasi-ordered by embeddings preserving the colours. A quasi-order is wqo if every infinite sequence has an earlier term below a later one. For **labelled-wqo**, require wqo for every fixed wqo of vertex labels, with the labels allowed to increase.

**Theorem.** For any graph family $\mathcal C$, the following are equivalent.

1. $\mathcal C$ is 2-wqo.
2. $\mathcal C$ is wqo with every finite set of exact vertex labels.
3. $\mathcal C$ is labelled-wqo.
4. The hereditary closure $\mathcal H$ of $\mathcal C$ is labelled-wqo.

They imply bounded rank-width and hence bounded clique-width. In particular **no hereditary assumption is needed** in Theorem 1.4 of Duron, Mählmann and Toruńczyk [D, p. 2, footnote 2]. The same footnote already explains that three colours suffice without heredity: the extra colour simulates deletion. The issue here is that using one of just two colours for deletion leaves no colour for markers on the subgraph.

Only $1\Rightarrow4$ needs proof. Throughout we assume 1. The hereditary closure $\mathcal H$ is **unlabelled** wqo: choose extensions to $\mathcal C$ and colour the retained vertices red and all others blue. We do not assume any labelled wqo for $\mathcal H$.

We use the following strategy.

* Every fixed directed flip has bounded finite distances on $\mathcal H$. In proving this, colour several long intervals in an ambient member of $\mathcal C$. A colour-preserving embedding could send the gaps outside the target interval. Such a failure to follow the target produces **two different continuations** of an interval, on both ends. We prove that the resulting uncoloured graphs violate wqo of $\mathcal H$.
* We get the double separators of [D, Appendix D] in $\mathcal C$ using the growth construction of insulators from [F]. It matters that each *earlier* height has its own cost bound independent of later heights. This allows mixing to propagate from one large red layer towards the other even for embeddings of the **whole** ambient graphs.
* A bounded-witness argument gives bounded rank-width; [G, Section 5] then gives labelled-wqo.

## 2. Intervals

A directed flip for a finite alphabet and a table $F$ of bits has an arc $u\to v$ between distinct vertices when their adjacency disagrees with $F(w_u,w_v)$, where $w$ assigns the letters. The table need not be symmetric. Let (D) assert that for every fixed alphabet and table, the finite directed distances are uniformly bounded on the class, over all letter assignments.

Suppose (D) fails on $\mathcal H$. As in [G, Section 2], there is a bi-infinite word $w$ over a finite alphabet of $q$ occurring letters and an $R$ such that every $R$-letter factor contains every letter, and each finite interval, with the graph
$$
 E(i,j)=F(w_i,w_j)\oplus [j=i+1]\qquad(i<j), \tag{1}
$$
belongs to $\mathcal H$. Indeed a directed shortest path has exactly these forward agreements and disagreements, and compactness and a minimal subshift give the recurrent word. In this part of the proof **interval** means a finite graph with its given representation (1). Embeddings preserve the graph, not necessarily the representation.

### 2.1. Rigidity estimates

Use the constants $d=\operatorname{rank}_{\mathbb F_2} F$ and $M$ of [G, Section 2]. We spell out the slightly stronger order information from that proof. At a cut of rank at most $d+1$ in an interval, at most $M$ positions are in short runs (length below $R+4$). If there is a long run of one side followed by a long run of the other, the rank is at least $d+1$, and no vertex of the second side precedes the first long run nor any of the first side follows the second long run. Thus when both sizes exceed $M$ there is exactly one long run of each side and all short runs occur between them. The estimates follow in [G] by bounding switches with a triangular matrix, then using a copy of the table and one or two consecutive-pair pivots.

Consequently, in an embedding of an $n$-position interval into another interval, for $n>4M+4$, we can orient the target so that the following hold.

* For any $M<k<n-M$, the first $k$ images in target order include the first $k-M$ source positions and exclude all positions beyond $k+M$. Indeed pull back the target prefix cut, of rank at most $d+1$. The cut must have one of the two orientations just described, and the choice cannot change with $k$, since the two opposite source endpoints would have to exchange membership in nested prefixes.
* Images of ranks $M+1,\ldots,n-M$ are consecutive in the target. An unused position between them would allow a cut of rank at most $d$ on the images, without any consecutive cross toggle. Moreover, for $M+2\le k\le n-M-1$ the image of rank $k$ has source position within $M$ of $k$, by the first assertion.

Reversing one of the two orders just transposes the relevant table for the estimates; all constants are unchanged. In particular a long embedding has a unique largest run of consecutively occupied positions, containing all but at most $2M$ images. The order and position estimates apply also to the **inverse** embedding on any long, fully occupied target run.

Put
$$
 L=100(M+1)(R+1),\qquad D_0=100L,\qquad T=10^4D_0,\qquad r=3T.
$$

### 2.2. A clean end

Here is a local observation used to detect the two continuations. A graph $Y$ has a specified interval $Z$ as an induced subgraph. On a consecutive subinterval $W$ of $Z$ suppose every vertex outside $Z$ has adjacency to $W$ given by a function of its letters (a separate function for each outside vertex). Call $W$ **regular**.

Embed an interval $I$ in $Y$. Let $J$ be a maximal consecutive run in $Z$ entirely occupied by images of $I$, and let $z$ be a position of $J$ at least $10L$ positions from both of its ends. Use a direction along $Z$ called right. Suppose the last $L$ positions of $J$ are in a single regular subinterval. Orient $I$ in the direction corresponding to right under the inverse embedding $J\to I$, using Section 2.1. Write $t$ for the preimage of $z$. Let $S$ be the set of images of the suffix of $I$ strictly after $t$, and $J^+$ the positions of $J$ strictly after $z$. Then
$$
 |S\mathbin{\triangle} J^+|\le 5L. \tag{2}
$$

To prove this, write $g$ for that inverse embedding. A consecutive run $B$ of $I$ in $g(J)$ contains all but at most $2M$ points of $g(J)$. It contains $t$, by the order estimates. The last point $y$ of $B$ maps to one of the last $4M+4$ positions of $J$: its rank in $g(J)$ is within $2M$ of the end, so the prefix estimate for $g$ gives the assertion.

If at least $L$ positions of $I$ follow $y$, let $x$ be its immediate successor. This lies outside $g(J)$. Find a later $x'$ of the same source letter as $x$ outside $g(J)$, possible by recurrence since only $2M$ outliers are allowed. Also find an earlier $y'\in B$ whose image has the same target letter as that of $y$ and is among the last $L$ positions of $J$. Indeed recurrence in those $L$ positions, omitting the last $4M+4$ and at most $2M$ outliers, gives such a point. Both $x,x'$ have equal adjacencies to $y,y'$ respectively in the sense that
$$
 E(x,y)=E(x,y'),\qquad E(x',y)=E(x',y').
$$
For an image outside $Z$ this follows by regularity; for one in $Z$ but outside $J$ it follows by (1), since maximality excludes an occupied position immediately next to $J$. But in the source the comparison with $x'$ gives equality of the two untoggled bits for $x$, and only $xy$ toggles. This is impossible.

Thus fewer than $L$ positions follow $B$. The suffix after $t$ has fewer than $L$ points outside $g(J)$, and within $g(J)$ it cuts the sorted list within $M$ positions of the rank of $z$ in $J$. The prefix estimate for $g$ shows that this changes membership from $J^+$ on at most $2M+2$ points. This proves (2). The same proof applies towards the other end.

### 2.3. Building double continuations

In an ambient graph in $\mathcal C$ choose an interval with five consecutive blue runs each of length $n$, separated by four gaps each of length $T$. Leave $r$ spare positions before and after the five runs. Colour only the five runs blue; all other vertices of the **ambient graph**, including the gaps, are red. Such choices are possible for every $n$. Take $n$ tending to infinity so rapidly that any later length $N$ exceeds $100(n+10r)$. By 2-wqo, there are forward colour-preserving embeddings with arbitrarily large source $n$ (apply wqo to each tail). Identify the source with its image under such an embedding. The two represented intervals now coexist in the target ambient graph.

For each source blue run $B$ the images all belong to target blue positions, so by Section 2.1 they have a consecutive occupied run $A$ in the target interval, of length between $n-2M$ and $n$, in a single target blue run. Orient the target locally to agree with $B$. Use the largest such $A$.

First consider the middle source blue run. At either end compare the $r$ source positions extending $B$ on that side with the $r$ natural target positions extending $A$ on the corresponding side. These windows exist, including at the extremes because of the spares. Say that end **fits** if fewer than $D_0$ of the source window positions are outside the corresponding target window.

**Case I: neither end fits.** Let $P$ be $A$ with its two natural windows and $Q$ the image of $B$ with its two source windows. Both are represented intervals, and each end of $Q$ has at least $D_0$ points outside the corresponding natural window. Take the uncoloured induced graph $X$ on their union. It belongs to $\mathcal H$.

**Case II: one end fits.** Orient both intervals so this is the right end. Let $B'$ be the next source blue run and $A'$ its largest consecutive occupied run. Then $A'$ is in the next target blue run to the right, oriented consistently, and the number $s$ of target positions between $A,A'$ satisfies
$$
 T\le s\le T+D_0+2M. \tag{3}
$$
Indeed at least $T-D_0$ red positions and $2T-D_0$ blue positions in the natural window are needed for the gap and the first $2T$ positions of $B'$. At most $2M$ of the latter images are outside $A'$. The first red positions in that window can occur only within $r$ of the right boundary of the target blue run containing $A$. The new long disjoint run $A'$ cannot fit to the right of $A$ before that boundary, and must meet the window. It must thus be in the next blue run: the final spare region contains no blue, and the window cannot reach a further blue run. Its orientation follows from Section 2.1 since the initial $2T$ positions of $B'$ have images in $A'$ within $r$ of its left end, with more than $2M$ such images. Counting its positions in the window gives $3T-s\ge 2T-D_0-2M$, proving (3).

Now take $P$ to be the entire target interval from $A$ through $A'$, extended by $T$ on both outer ends, and $Q$ the source interval from $B$ through $B'$, extended by $T$ on both outer ends. Again take the uncoloured induced graph $X$ on their union. The two **outer** extensions of $P$ are entirely blue since $N>100(n+10r)$ and the inner ends are close to the intervening target gap. Those of $Q$ are entirely red, since the two source runs are both internal among the five. On each end all $T$ points of the $Q$-extension are therefore outside the corresponding natural extension.

### 2.4. Why these uncoloured unions form a bad sequence

Thin to a single case with $n$ tending to infinity. In each union the interval $P$ has either one long shared run $A$ or two, $A,A'$. These runs are fully occupied also by $Q$, and their orders in $P,Q$ agree up to the bounded errors in Section 2.1. There are only boundedly many points outside the shared runs, uniformly in $n$ (for instance at most $20r$). All but a bounded margin of each shared run in $P$ is regular for $X$ with $Z=P$.

Here are details of the last assertion. Trim $2L$ at both ends of a shared run. Every point of $Q$ outside $P$ lies, in $Q$ order, either entirely before the trimmed interval or entirely after it, with no consecutive contact with it. This follows by the prefix estimates applied to the embedding of the corresponding blue run into the target interval: outliers outside $A$ or $A'$ have image ranks in the first or last $2M$ and hence source positions within $4M+4$ of the ends. For two points of the trimmed interval with the same $P$-letter, their adjacencies agree to a set of earlier points in the shared run representing every $Q$-letter, also earlier in $P$ and not consecutive to either point in either representation. To obtain these representatives take a length-$R$ source segment between distances $L$ and $L+R$ from the left end of the blue run, using the order and gap estimates. The analogous statement holds for later points. Consequently the two points have identical comparison bits in $Q$ from every earlier letter and towards every later letter. In particular each point outside $P$ has identical adjacency to them, proving regularity.

Suppose a fixed sufficiently large $X$ of this sequence embeds into a much later $Y$ with its natural interval $Z=P_Y$. Write $f$ for the embedding. We may assume, by thinning in advance, that each regular trimmed run of any later term is longer than ten times the size of every earlier term. We describe how to apply (2) to **both** $P$ and $Q$ of $X$.

Choose a point $u$ well inside the first shared run $A$ of $X$ for which $z=f(u)$ lies at least $10L$ positions from both ends of a consecutive run of target $Z$ occupied by images of common points. This is possible uniformly for large source $n$. Indeed the middle half of $A$ is a common set of vertices and is an interval in $P$. At most $20r$ of its images can be outside $Z$. There is thus an arbitrarily long consecutive source subinterval mapped entirely into $Z$, and the pure interval embedding estimate gives the required fully occupied run. Choose $u$ central in that subinterval, which we can take of length at least $100L$.

The two maximal occupied runs through $z$, using $f(P)$ and $f(Q)$ separately, each have length at most $|X|$. In **one common direction** from $z$ their last $L$ positions are regular, in the sense of Section 2.2. To see this, along $Z$ the exceptional positions before, between and after its trimmed runs are in at most three clusters of bounded length (at most $20r$ each), separated by more than $10|X|$. In choosing the long source subinterval above, also discard the preimages of these clusters enlarged by $20L$ on either side, still a bounded number. We can ensure $z$ is that far from every cluster. At most one cluster is within $2|X|$, so go away from it, or either way if none is close. This gives the asserted regular ends.

The corresponding source directions on $P$ and $Q$ agree. In fact, two points spaced $5L$ apart within the long common subinterval near $u$ have the same order in $P,Q$, by the estimates for the shared run; their images are deep in both occupied runs and separated by more than $2M$. Section 2.1 for the inverse embeddings therefore orients both source orders consistently. Reverse the source orders together if necessary.

Let $S_P,S_Q$ be the two source suffix image sets from (2), and $J_P^+,J_Q^+$ the occupied portions to the chosen side of $z$. The latter are nested because both start immediately next to $z$. Hence (2) gives
$$
 |S_Q\setminus S_P|\ \le\ 20L+\max(0,|S_Q|-|S_P|). \tag{4}
$$
In Case I the lengths of the two suffixes differ by at most $10M+10$, by the position estimate at $u$ and the equal window lengths. But the $D_0$ source continuation points missing the natural window also miss the rest of the corresponding $P$-suffix: the run $A$ is occupied by images of $B$ itself. They thus give at least $D_0$ members of $S_Q\setminus S_P$, contradicting (4). In Case II the suffix lengths differ by at most $D_0+20M+20$ by (3), the shared run length bounds and the position estimate at $u$. Each of the $T$ outer red points on the chosen side misses the entire $P$-suffix except possibly the intervening gap between $A,A'$. In fact no such red point can land in that gap's red portion if the fitting gap already occupies it, apart from fewer than $D_0$ exceptions: the fitting source gap sends at least $T-D_0$ distinct red vertices into the natural window, which has only the one red gap of length $T$. Thus $|S_Q\setminus S_P|\ge T-D_0$, again impossible.

Both cases contradict unlabelled wqo of $\mathcal H$. We have proved (D).

## 3. Bounded-height separators in the ambient family

This step takes place in $\mathcal C$, **not** in its hereditary closure. We use monadic dependence of $\mathcal H$. For example, apply [B, Lemma 1] to Section 2: in that lemma's proof the comparison table is formed from generic ordered types of distinct vertices, which in the graph case are just the two possible adjacency values. Thus no extra field-valued tables are needed. Alternatively, the unlabelled wqo implication [U] applies directly. These are companion research arguments; either one suffices.

### 3.1. Prefix control in the insulator construction

We record precisely the input from Dreier, Mählmann and Toruńczyk [F]. Use their insulators and notation, with rows numbered from bottom to top. By [F, Theorem 13.1 and Proposition 7.10], for each fixed height $h$, in a graph in our family and with a sufficiently large given vertex set, we can obtain an insulator of height $h$ with as many columns as requested, each having a vertex of the given set in the bottom cell. There are bounds $k_j$, depending only on the family and $j$, on the costs (numbers of colours) at the intermediate heights $1\le j\le h$ in the growth construction. We use insulators obtained by this construction.

We need the following consequence. In the **final** grid, for every $j\le h$ there is a colouring with at most $k_j$ colours (increasing the fixed bounds if necessary) with this property:

If a nonempty set $S$ of a single colour is in a single row $t<j$, in columns $l$ through $u$ strictly away from both boundary columns, then every vertex **mixed** to $S$ (outside it and adjacent to some but not all of it) lies in a row at most $t+1$ and in columns $l-1$ through $u+1$.

Here is the verification, including the prefix issue. The proof of [F, Proposition 7.10] starts with singleton columns and uses subsequence restrictions, at most one conversion from orderless to ordered and row-extensions [F, Definition 7.5, Lemmas 7.6, 7.7 and 7.9]. The cost at each stage is bounded recursively in terms of earlier costs and the fixed prepattern bounds for that height and cost. Row-extension retains all previous cells. Subgrid operations discard columns or group intervals of columns, identically in all the retained rows.

* If the height-$j$ stage is ordered, the final first $j$ rows are obtained by the same succession of ordered subgrid operations on that stage alone. They form an ordered insulator in the **whole graph** with its original cost by [F, Definition 5.5 and Lemma 5.9]. Its colours work. Indeed a vertex outside this grid is homogeneous by (O.3). A vertex in a row not close to $t$ is homogeneous by (O.4.1), since its adjacency in the flip vanishes. For a vertex in a close row but at least two columns to one side of the entire set, (O.4.2)–(O.4.4) make adjacency depend only on the two colours, rows and side.
* If the height-$j$ stage is orderless, a column there is a ball of radius $j-1$ in a fixed flip, with its rows the distance layers [F, (U.1)]. In the final first $j$ rows each column consists of whole retained such columns, possibly grouped after conversion; the conversion in [F, Lemma 7.9] does not change the cells. A vertex mixed to $S$ has a flipped neighbour in $S$, because the unflipped correction is constant there. It must thus be in the same original column as that neighbour in a row at most $t+1$. That entire column was retained in the group. This proves the assertion also in this case.

In particular the bound for $j$ is **not** replaced by the final cost $k_h$.

### 3.2. Two red layers

We claim that for some $h$ there is a fixed bound on the number of columns with a nonempty top cell in these constructed height-$h$ insulators. Suppose otherwise. For heights tending to infinity we can select arbitrarily many such columns, away from both ends of the grid by at least the height, and pairwise nonconsecutive. Apply the extraction of [D, Lemma D.8]: choose a downward path within each column from its top cell, omit the top row, and thin the columns to equal sequences of final colours. We obtain a pattern of $h-1$ layers of arbitrarily large common width. More explicitly:

* each layer is homogeneous, a clique or an independent set;
* between any two nonconsecutive layers adjacency is constant;
* between consecutive layers it is one of $=,\ne,<,\le,>,\ge$ on the column indices.

These are precisely the conclusions of the extraction, not an assumption that all patterns in the hereditary closure have been excluded. By a diagonal subsequence we have infinite descriptors numbered from row 1: the within-layer bits $c_a$ and nonconsecutive bits $H(a,b)$ for $a+1<b$, and the consecutive comparisons. Any requested initial length occurs with arbitrarily large widths and arbitrarily large margins in the constructed grids.

We can choose a fixed $a$ and arbitrarily large $b$ with the following property. After marking many vertices of each of layers $a,b$ red, and optionally **one** red auxiliary vertex in a further fixed layer $e$ nonconsecutive to both, no vertex of the first red layer and vertex of the second red layer are twins on the red set. Here twins have equal adjacency to all other vertices of that set outside the pair. Indeed:

* If for some $a$ the three bits $c_a,c_b,H(a,b)$ are not all identical for arbitrarily large $b$, another vertex in one of the layers distinguishes the pair.
* Otherwise for each fixed $a$ they all agree for every sufficiently large $b$. All $c_a$ then have the same value $c$. If $H(a,e)\ne c$ for some $a+1<e$, the auxiliary vertex in $e$ distinguishes the layers, since $H(e,b)=c$ eventually.
* In the remaining case all nonconsecutive bits are $c$. By taking one vertex per layer in a finite initial segment we can make each consecutive bit $1-c$: use sufficiently many ordered indices, choosing equality or a strict inequality at each step as needed. This gives arbitrarily long paths in the fixed constant-$c$ flip on induced subgraphs, contrary to (D).

Now take such $b$ increasing with each next one larger than $b+2$. At each choice use the first $b$ layers of an occurrence of the descriptors. Colour red the entire selected layers $a,b$ of common width $m$, and the single auxiliary vertex if needed; colour all remaining vertices of the ambient member of $\mathcal C$ blue. Take $m$ as large as required below, and column margins at least $b+3$.

There must be a colour-preserving embedding into a later term with upper red layer $b'>b+2$. Each target red layer consists of twins on the red set, also in the auxiliary-vertex case. Thus no target red layer contains images from both source red layers. As only one target vertex at most is auxiliary, each source red layer maps, except possibly one vertex, to one of the two target red layers, and these assignments are distinct. Discard from the list of source column indices any with an endpoint mapping to that auxiliary. We have at least $m-2$ indices left. Traverse the source layers from whichever of $a,b$ maps to target $a$ towards the one mapping to $b'$. This works in either direction.

Apply Section 3.1 to the target grid at height $j=b+2$, with its $k_j$ colours. The initial images are in row $a$, with large margins from the boundaries. Suppose the current indices have images in rows at most $a+t$ after $t$ steps, and the column margins have shrunk by at most $t$. Thin to a common row and colour, keeping at least a fraction $1/(j k_j)$ of the indices. In the next source layer take the same indices. All but at most one of the corresponding vertices are mixed on the retained current set, for any of the six comparisons, provided at least two indices were kept. Their images thus move up at most one row beyond the present bound, and the allowed column span expands by at most one on either side. Use these indices for the next step.

The source width can be chosen in advance to sustain this for all $b-a$ steps: for instance start with $m-2\ge(4j k_j)^{b+1}$. These bounds depend on the **source** $b$, not on the target height. At the end we still have images in rows at most $b$ which have to be in row $b'$, a contradiction. This proves the claim.

### 3.3. Separators and rank-width

Fix the height $h$ from the claim. As in [D, Lemmas D.9–D.10], given $m$ we can therefore start with a sufficiently large set $W$ and obtain $m$ consecutive columns with empty top cells: demand many more columns than $m$ times one plus the bound from the claim. The following **double** form of the separator suffices. Partition the graph into $P_1,\ldots,P_m$, each meeting $W$, using these columns. Put all grid columns to the left, and everything outside the grid, in $P_1$ as well; put all columns to the right in $P_m$ as well. If two parts $P_\alpha,P_\beta$ are omitted, $\alpha<\beta$, the rank between the union strictly between them and the union strictly outside them is at most a fixed $k$, say $k=h k_h$. Indeed, vertices in the middle are all interior and in columns not close to any exterior column. For a fixed exterior vertex its adjacency there depends just on row and colour, by the same insulator rules used in Section 3.1. Thus there are at most $h k_h$ distinct middle rows in the adjacency matrix. This is the double separator argument of [D]; no single-part version is needed.

For clarity, bounded witnesses for well-linked sets in ambient graphs follow even more directly from the hypothesis. A set $W$ is well-linked if the binary cut-rank at every vertex subset $A$ is at least $\min(|W\cap A|,|W\setminus A|)$. For any fixed $p$, colour $p$ well-linked vertices red and all other vertices blue, in members of $\mathcal C$. This subclass of the coloured family is wqo and so has a finite coinitial subset: otherwise we could successively choose an element above none of the earlier ones. Every such $p$-set thus stays well-linked in an induced subgraph of size at most a fixed $b(p)$, the image of a coinitial representative (all $p$ red vertices are hit). This reasoning does not delete vertices from $\mathcal C$ while assuming 2-wqo survives the deletion.

If rank-width were unbounded, by Oum and Seymour as used in [D, Theorem 2.2] there would be arbitrarily large well-linked sets in members of $\mathcal C$. Set $s=k+1$, $p=2s$, $b=b(p)$ and use the partition above with
$$
 m=(b+1)+s+(b+1)+s.
$$
Choose one vertex of the well-linked set from each of the $s$ parts of the second segment and each of the $s$ parts of the last segment. These $p$ vertices are well-linked. Their bounded witness misses at least one part of each of the two $(b+1)$-part segments. Omit these two missed parts. On restriction to the witness the double separator is a cut of rank at most $k$ separating the two $s$-sets, impossible.

We have bounded rank-width on $\mathcal C$, hence on $\mathcal H$ by restriction. Together with (D) on $\mathcal H$, [G, Proposition 5] now gives labelled-wqo on $\mathcal H$. This completes the proof. $\square$

## Sources and dependencies

* [D] J. Duron, N. Mählmann and S. Toruńczyk, [Hereditary 2-WQO Graph Classes Have Bounded Clique-Width](https://arxiv.org/pdf/2607.10939v2#page=2), Theorem 1.4 and footnote 2; Lemma 3.3 and Appendix D. Footnote 2 begins: “We don’t know whether the heredity assumption can be dropped in this statement.” Its three-colour observation is not the two-colour assertion proved here.
* [F] J. Dreier, N. Mählmann and S. Toruńczyk, [Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes](https://arxiv.org/pdf/2403.15201), Definitions 5.2, 5.5, 7.5; Observation 5.7; Lemmas 5.9, 7.6, 7.7 and 7.9; Proposition 7.10 and Theorem 13.1.
* [G] [Two distinguished vertices suffice for labelled well-quasi-ordering of hereditary graph classes](../../../projects/named-points-countable-completions/pouzet-two-named-vertices/PROOF.md), Sections 2 and 5, especially Proposition 5.
* [B] [Two constants and labelled well-quasi-ordering for finite binary signatures](../../../projects/named-points-countable-completions/pouzet-two-named-vertices/BINARY.md), Lemma 1.
* [U] [Unlabelled induced-subgraph well-quasi-ordering implies monadic dependence](../r208-unlabelled-wqo-monadic-dependence/PROOF.md), alternative proposed dependency for the first paragraph of Section 3.

The cited papers [D] and [F] are inputs; [G], [B] and [U] are companion research drafts, not external validations of the argument here.
