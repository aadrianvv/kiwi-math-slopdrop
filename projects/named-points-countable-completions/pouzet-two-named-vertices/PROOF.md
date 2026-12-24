# Two distinguished vertices suffice for labelled well-quasi-ordering of hereditary graph classes

> **Verification campaign (2026-12):** VERIFIED (internal full read, not formal verification or external peer review) · [Report](../../../review/reports/r295.md)

This is the shared graph proof for the [binary theorem](BINARY.md) and its [countable companion](../pouzet-countable-completion/PROOF.md), not a separate ranked result.

## 1. Statement

All graphs are finite, simple and undirected. Classes are closed under isomorphism. Embeddings preserve both adjacency and nonadjacency. A class is **hereditary** if closed under induced subgraphs. A quasi-order is a **wqo** if every infinite sequence contains a pair in nondecreasing order with increasing indices. Write:

* **(P)** The graphs in $\mathcal C$ with two distinct named vertices are wqo. That is, an object is $(G,x,y)$, and the two vertices must map to the respective names.
* **(L)** For every wqo $Q$, the graphs in $\mathcal C$ with arbitrary maps $V(G)\to Q$ are wqo under embeddings weakly increasing the labels.

**Theorem.** For every hereditary class $\mathcal C$, **(P)** and **(L)** are equivalent. In particular either condition implies bounded rank-width.

This answers the two-constants conjecture stated by Oudrar, Pouzet and Zaguia [OPZ, abstract and introduction]. In particular it answers [DL] Conjecture 42 (Conjecture 45 in the full version), which asks for binary-colouring WQO rather than all wqo labels. The two named vertices are not two arbitrary vertex sets. Allowing the two names also to coincide gives the same conclusion: this hypothesis includes (P) and follows from (L) using finitely many exact labels. Certainly (L) implies (P), by three exact labels, two of them singletons. We prove the converse.

**Context and dependencies.** Dumas and Lopez [DL] study the bounded clique-width case, including a periodic antichain statement (Theorem 6 and Section 6) which as stated already gives the two-point conclusion there. Duron, Mählmann and Toruńczyk [DMT] prove bounded clique-width under wqo with *all binary colourings*, and obtain the corresponding labelled equivalence. We do not assume wqo for all binary colourings. We use [DMT]'s separator lemma for pattern-free classes and their overall separator strategy. We use the forward Ramseyan splits of Colcombet [C] and build on the branch-stretching, directed obstruction and gap-embedding ideas of [DL]. We supply the bounded-width argument we need directly, with no regular-language, definability or periodic-obstruction hypothesis on the class. In particular the words in Section 2 need not be periodic.

For a finite nonempty alphabet $\Sigma$, a function $F:\Sigma^2\to\{0,1\}$, and a colouring $a:V(G)\to\Sigma$, form a digraph by putting
$$
 u\longrightarrow v\quad\Longleftrightarrow\quad
 u\ne v\ \text{ and }\ [uv\in E(G)]\ne F(a(u),a(v)).
$$
The table need not be symmetric. Call this a **directed flip**. Introduce the condition

* **(D)** For each $\Sigma,F$ there is $D(\Sigma,F)<\infty$ bounding every **finite** directed distance in every such flip of every member of $\mathcal C$, uniformly over the colouring.

The proof is in three parts. First (P) implies (D) and excludes Brignall–Cocks patterns. Next the separator lemma and a bounded-witness argument using (D) give bounded rank-width. Finally bounded rank-width together with (D) implies (L). Thus for hereditary classes we also obtain a characterization by the conjunction of bounded rank-width and (D).

## 2. Arbitrary long directed paths of shortest length

**Lemma 1.** For hereditary classes, (P) implies (D).

Suppose (D) fails at some fixed $\Sigma,F$. Take arbitrarily long directed shortest paths. On the vertices of each, in path order, the original graph has the form
$$
 [ij\in E]=F(w_i,w_j)\oplus [j=i+1]\qquad(i<j), \tag{1}
$$
where $w$ is the word of colours and $\oplus$ is addition modulo two. Indeed a forward arc skipping a vertex would shorten the path. By heredity all graphs of factors, still given by (1), belong to the class.

There is a bi-infinite word $z$ whose every finite factor is realized in this way, such that every letter occurring in $z$ occurs in every interval of some common length $R$. To see this, center longer and longer words and take a diagonal limit. The set of bi-infinite words all of whose factors are realized is now nonempty, closed and shift-invariant. Take a nonempty minimal closed shift-invariant subset (by compactness applied to nested families). Every orbit in it is dense. For each occurring letter, the shifts of its origin cylinder cover the subset and a finite subcover gives bounded gaps. Take a common bound. No recurrence assumption on the initial words, or periodicity of the limit, is used.

Restrict $F$ to the occurring alphabet of size $q$. Put $d=\operatorname{rank}_{\mathbb F_2} F$. In an arbitrary finite interval of $z$, partition the positions into $A,B$ and take the rank of the cross adjacency matrix over $\mathbb F_2$. We need these facts, with
$$
 L=2q^2(d+2),\qquad M=(L+1)(R+4).
$$

1. At rank at most $d+1$, membership switches between adjacent positions at most $L$ times. Indeed, fix a direction $A$ to $B$ and letters $a,b$. For the $t$ switches of this kind take the left positions in order as rows and their successors in order as columns. Above the diagonal the entries are $F(a,b)$, on it they are $1-F(a,b)$. Adding the constant matrix of value $F(a,b)$ gives a unit lower triangular matrix, whence $t\le d+2$. The same argument applies after interchanging $A,B$.
2. Call a run long if its length is at least $R+4$. At rank at most $d+1$ at most $M$ positions are in short runs. If there is a long $A$-run followed, not necessarily immediately, by a long $B$-run, the rank is at least $d+1$. Further, if any $A$ occurs after that $B$-run, the rank is at least $d+2$.

For the second assertion, take base rows representing each letter in the first $R$ positions of the long $A$-run, and base columns representing each letter inside the long $B$-run with its first two and last two positions excluded. This gives $F$. Add the last row $u$ of that $A$-run and the column $v=u+1$ in $B$. Subtraction of the base row of the same letter as $u$ gives a unit at $v$ and zeros on base columns, increasing rank by at least one. If $A$ occurs after the indicated $B$-run, take $x$ immediately following that run and $y=x-1$ its last position. Add row $x$ and column $y$. On all earlier chosen rows column $y$ agrees with the base column of its letter, but on $x$ the two differ: both positions precede $x$ and only $y$ is consecutive. This proves the further increase. By reversing the word (transposing $F$) and swapping the sides if needed, at rank at most $d+1$ there can likewise be no $B$ before the long $A$-run.

Consequently, at rank at most $d$, one side has at most $M$ positions. At rank at most $d+1$, if $|A|=M+1$, no $A$-position can have more than $2M+2$ positions on **each** side of it in the interval. Otherwise a long $B$-run occurs on each side, since there are at most $M$ short-run positions and only $M+1$ positions in $A$. There is also a long $A$-run. If it lies before the right long $B$-run, no $B$ can be before it and no $A$ after any subsequent long $B$-run, contradicting the indicated position between long $B$-runs. If it lies after the right long $B$-run, apply the reversed argument.

Now consider any embedding of one such interval graph of length $n$ into another. Pulling back a prefix cut in the target gives rank at most $d+1$, by (1), since there is just one possible cross toggle. Thus a source vertex more than $2M+2$ positions from both ends cannot be among the first or last $M+1$ images in target order: cut off those images and apply the preceding conclusion. Between the images of two such deep vertices there is no unused position. Indeed, cutting immediately after an unused position would leave more than $M$ images on each side but no cross toggle, giving rank at most $d$. In particular the two images are at distance at most $n-1$ in the target order. None of this requires the embedding to respect the word, the order or the colours.

Take intervals of lengths $n_i>2h+2$, where $h=2M+4$, growing so that $n_{i+1}-2h-1>n_i$. Name the two vertices with $h$ positions before the first and $h$ positions after the second. The image distance bound precludes every forward embedding. This contradicts (P). $\square$

## 3. Excluding Brignall–Cocks patterns with just two names

We use [DMT, Definitions 3.1–3.2]. An $(m,r)$-pattern has $r$ consecutive layers each indexed by $[m]$. Each layer is a clique or independent; nonconsecutive layers are completely joined or completely nonjoined. Each consecutive pair has adjacency determined by comparing the indices with one of
$$
 =,\ \ne,\ <,\ \le,\ >,\ \ge .
$$
A class is **pattern-free** if some $(m,r)$-pattern size is excluded as an induced subgraph, i.e. no pattern of that size occurs.

**Lemma 2.** A hereditary class satisfying (P) is pattern-free.

Suppose otherwise. By taking patterns with both parameters tending to infinity and diagonalizing the finitely many descriptors on each initial sequence of layers, we may work with a sequence of layers indexed by $0,1,\dots$, each indexed internally by $\mathbb Q$. Every finite selection of vertices is realized in $\mathcal C$: replace its finitely many rational indices by their order ranks in a sufficiently large pattern agreeing on the required initial layers. Write $c_i$ for the bit within layer $i$ and $H(i,j)$ for the bit between layers $i<j-1$. These bits, without the comparison relations on consecutive layers, form the **skeleton**.

A vertex outside a pair is *mixed* to it if adjacent to exactly one member. On any finite interval of layers take a pair per layer, proceeding from left to right, with both new vertices mixed to the previous pair. For equality or inequality copy the previous indices; for any order comparison choose two distinct rational indices strictly between the previous ones. We can do the same from right to left by reversing comparisons.

**Alignment.** Name the two vertices of the first pair. Every embedding between these strips takes the successive pairs to the corresponding pairs, as sets. Indeed a vertex mixed to a pair in one layer can only belong to a neighboring layer; the preceding layer, if present, is already occupied. This induction works also in a target having one extra vertex with index smaller than all selected pair indices, since this extra vertex is not mixed to any pair. Only alignment of layers is asserted, not preservation of the order of the indices.

In particular the collection of finite skeleton prefixes beginning at arbitrary layers is wqo under the prefix order: for each prefix choose a strip, and an embedding forces prefix agreement. This implies that only finitely many distinct infinite skeleton rays start at the various layers. Otherwise by diagonal selection we have distinct rays converging in finite-prefix topology to a ray, omitting the limit itself. Pass to a subsequence with strictly increasing first differing prefix lengths relative to that limit. The prefixes through the first differences are an antichain. Thus two rays agree, say at starts $a_0<b_0$. On a tail the skeleton is invariant under simultaneous translation by $p=b_0-a_0$. Discard the initial segment, reindex that tail from zero, and extend its skeleton to all integer positions by translating finite portions by multiples of $p$. Each finite interval can still be used by moving it back to the tail. No periodicity of the consecutive comparison relations is asserted or needed.

Fix a right-hand phase $a$ modulo $p$, represented by an integer. A positive integer $D$ gives a **return through $s$** if
$$
 H(a-d,a)=H(a-d,a+D)\qquad(2\le d\le s). \tag{2}
$$

**Arbitrarily long returns.** Choose positive integers $s_i\equiv a\bmod p$ with $s_{i+1}>2s_i$. On layers $[0,2s_i]$ use the aligned strips, naming the first pair, and add one vertex in layer $s_i$ of index smaller than all pair indices. In any forward embedding, all target vertices in layers $[0,2s_i]$ have been occupied by the aligned pairs, since the target extra vertex lies farther away. Hence the source extra vertex maps to a layer $j>2s_i$. Comparing its adjacencies to the pairs at $s_i-d$ gives (2) with $D=j-s_i>s_i$. By (P) such embeddings exist in every tail of the sequence.

**No late first failures.** If the first failures of (2) at finite $d=m$ were unbounded, take a sequence of shifts with strictly increasing such $m\ge3$. For each shift, name a vertex $x$ in layer $a$ and $y$ in layer $a+D$. Take pairs $P_d$ in layer $a-d$, $1\le d\le m$, choosing them from $m$ back to $1$, so that both members of $P_{d-1}$ are mixed to $P_d$ for $d\ge2$. Choose the index of $x$ so that at least one member of $P_1$ is mixed to $\{x,y\}$. This is possible because $y$ is uniform to $P_1$, while for any given vertex of $P_1$ either answer is attainable from $x$. Retain just these vertices.

The full set of vertices mixed to $\{x,y\}$ consists of $P_m$ and one or two members of $P_1$. This follows from the first failure at $m$. Pass to constant size of this set, either three or four. By (P) we can thin to an infinite forward embedding chain (infinite Ramsey on pairs, with the alternative of a bad sequence excluded). Every such embedding induces a bijection of mixed sets. Enumerate them with the terminal pair $P_m$ first. Fix embeddings between successive members of the chain. The composites from the first member induce permutations on the enumerations in a fixed finite group; two coincide. Between those two members the composite preserves the enumeration, hence maps $P_m$ to $P_{m'}$ and at least one vertex of $P_1$ to $P'_1$, where $m'>m$ and primes denote the target. But from the terminal pair, successive mixedness forces $P_{m-1},\dots,P_1$ onto $P'_{m'-1},\dots,P'_{m'-m+1}$. There is no available backward layer and neither named vertex is available. This is impossible.

Thus returns through a sufficiently large index hold for all $d\ge2$. For the chosen phase take two such full returns $D_1<D_2$ in the same residue modulo $p$, possible by the unbounded return construction. With $t=D_2-D_1$, for every $d\ge2$,
$$
 H(a-d,a)=H(a-d,a+D_2)
 = H(a-d-t,a+D_1)=H(a-d-t,a).
$$
Taking a common multiple $q$ of $p$ and the resulting periods for all phases, $H(i,j)$ for $i<j-1$ is determined by the two residues of $i,j$ modulo $q$: first fix the right phase, then the distance modulo $q$. Let $F$ be this ordered table. On arbitrarily many consecutive layers take one vertex per layer, greedily choosing each next rational index so its adjacency to its predecessor is the **opposite** of the table entry for their residues. All six possible comparisons allow this. In the directed flip by the residue colouring there is a forward path with no forward arc skipping a layer. Its ends are at arbitrarily large finite directed distance, contrary to Lemma 1. $\square$

## 4. A bounded witness for rank linkage

Write $\rho_H(S)$ for the binary rank between $S$ and $V(H)\setminus S$. This function is submodular. Indeed, for adjacency matrix $M_H$ the dimension of
$$
 U(S)=\{(x,M_Hx):x\text{ and }M_Hx\text{ vanish outside }S\}
$$
equals $|S|-\rho_H(S)$; these subspaces respect intersection and their sums lie in the subspace for the union.

**Lemma 3.** Suppose $\mathcal C$ is hereditary and satisfies (D). For every positive integer $s$ there is $b(s)$ as follows. Suppose $A,B$ are disjoint $s$-sets in $G\in\mathcal C$ and
$$
 \rho_G(S)\ge s\qquad (A\subseteq S\subseteq V(G)\setminus B).
$$
There is an induced subgraph $H$ on at most $b(s)$ vertices containing $A\cup B$ and retaining this property.

Take an inclusion-minimal such $H$, write $V=V(H)$, and call the separating sides $S$ of rank $s$ minimum sides. They include $A$ and $V\setminus B$, and are closed under union and intersection by submodularity. For each $v\notin A\cup B$, deletion of $v$ gives some separating cut of rank below $s$. Its $A$-side $S_v$ and $S_v\cup\{v\}$ are both minimum sides in $H$, since adding a single row or column raises rank by at most one. The rank between $S_v$ and $V\setminus(S_v\cup\{v\})$ is exactly $s-1$.

There is a chain of minimum sides
$$
 A=S_0\subset S_1\subset\cdots\subset S_N=V\setminus B
$$
adding one vertex at a time. Indeed, for a minimal strict enlargement $S\subset U$ among minimum sides and any $v\in U\setminus S$, the two minimum sides
$$
 S\cup(U\cap S_v),\qquad S\cup(U\cap(S_v\cup\{v\}))
$$
between them differ by exactly $v$, so must be $S,U$.

For every step from $S$ to $S\cup\{v\}$ in this chain the rank between $S$ and $V\setminus(S\cup\{v\})$ is at most $s-1$. To check this carefully, let $W=S\cap S_v$. Both $W$ and $W\cup\{v\}$ are minimum sides, by intersecting the two respective pairs of sides. On the columns outside $W\cup\{v\}$, row $v$ is independent of the rows of $W$: it is independent even of the rows of $S_v$ on the smaller column set outside $S_v\cup\{v\}$. Thus the rows of $W$ have rank $s-1$ on those columns. In the cut of $W$, column $v$ is therefore essential. It is still essential in the cut of $S$, because a dependence there would restrict to one on the rows of $W$ using a subset of the competing columns. Removing $v$ as a column gives the asserted rank drop.

At each cut $S_i$ choose an ordered row basis of size $s$. For $x\in S_i$ write $\xi_i(x)$ for its row coordinates, and for $y\notin S_i$ write $\eta_i(y)$ for the column of the $s$ basis evaluations at $y$. For $i<j$ let $T_{ij}$ be the $s\times s$ matrix expressing that basis at $i$, restricted to the columns outside $S_j$, in the basis at $j$. Thus
$$
 [xy\in E(H)]=\xi_i(x) T_{ij}\eta_j(y)\qquad(x\in S_i,\ y\notin S_j).
$$
Each $T_{ij}$ has rank at most $s-1$ by the rank drop through the first step from $S_i$.

On the alphabet of pairs $(\xi,\eta)$ of a binary $s$-row and $s$-column take the tables
$$
 F_T((\xi,\eta),(\xi',\eta'))=\xi T\eta'
$$
for all binary $s\times s$ matrices $T$ of rank below $s$. Let $D$ be a common bound in (D) for this finite list. If the chain has at least $R_{2^{s^2}}(D+2)$ cuts, the ordinary finite Ramsey number for pairs, select $D+2$ cuts on which all the matrices $T_{ij}$ agree, say with value $T$. They give $D+3$ nonempty blocks (the initial side, successive differences, and the final complement). Colour each vertex with its row coordinates at the cut immediately to the right of its block and its column evaluations at the cut immediately to the left, filling any missing entry with zeros. For an earlier and a later block with at least one intervening block, the two indicated cuts are strictly ordered, so the adjacency agrees with $F_T$ from earlier to later. An arc in the directed flip can advance by at most one block. By (D) there is no path from the first to the last block.

The set reachable from the first block thus contains $A$ and misses $B$. Every cross entry from it to its complement agrees with $F_T$, giving rank at most $\operatorname{rank}T<s$. This is a contradiction. Since the chain has $|V|-2s+1$ cuts we obtain the claimed bound, for example $b(s)=2s+R_{2^{s^2}}(D+2)$. $\square$

**Proposition 4.** A hereditary class with (P) has bounded rank-width.

We use the following two results in precisely the forms stated in [DMT, Theorem 2.2 and Lemma 5.1]:

* By Oum and Seymour [OS], graphs of unbounded rank-width have arbitrarily large well-linked sets $W$: for every $S\subseteq V(G)$ one has $\rho_G(S)\ge\min(|W\cap S|,|W\setminus S|)$.
* For every pattern-free class there are $k$ and $f$ such that given any $m$, any member $G$ and any $X\subseteq V(G)$ of size at least $f(m)$, there is a partition $P_1,\dots,P_m$ meeting $X$ in every part, with rank at most $k$ between the union of parts strictly before $P_i$ and the union of parts strictly after $P_i$, for each $i$.

By Lemma 2 the separator statement applies. Set $s=k+1$ and $m=2s+b(s)+1$ using Lemmas 1 and 3. If rank-width were unbounded, apply the partition to $X=W$ for a sufficiently large well-linked set. Choose one representative in $W$ from each of the first $s$ and last $s$ parts to form $A,B$, respectively. Well-linkedness gives the hypothesis of Lemma 3. Its bounded witness misses at least one of the intervening parts. On restriction to this witness the separator at the missed part gives an actual separating cut of rank at most $k$, a contradiction. $\square$

## 5. From directed distances and bounded rank-width to all labels

**Proposition 5.** Let $\mathcal C$ be hereditary, of bounded rank-width, and satisfy (D). Then it satisfies (L).

We give details to separate the argument from any extraction of repeated words. The method is to change the tree representing each individual graph until all long stretches have special edges that can safely be expanded in a tree embedding.

### 5.1. Palettes and splits

Fix a rank-width bound $r$, put $K=2^r$, and ignore the empty graph, which is harmless. By rooting a rank decomposition at a subdivision of an edge and ordering the children we have a plane binary tree with the vertices as leaves and every subtree of cut-rank at most $r$. A singleton can use the one-node tree. Within each subtree give the leaves colours in $[K]$ according to their exact neighbourhoods outside it: the number of row types is at most $2^r$. Along every edge from parent to child we may therefore put a map $[K]\to[K]$ taking the colour at the child to that at the parent. Fill in missing arguments arbitrarily. At each binary node a Boolean table on the two **child** colours specifies the edges between left and right subtrees: the colours determine the answer by changing one leaf at a time. Thus the representation consists of initial colours at leaves, upward maps on edges, and binary tables. Later we allow unary nodes also. Any extra $Q$-labels are carried at the leaves and play no role in the representation.

Let $\mathcal M$ be the finite monoid of maps on $[K]$ with $fg(z)=f(g(z))$. For ancestor $u$ and descendant $v$, let $[u:v]$ denote the product in downward path order (acting on colours upwards). A split assigns nodes levels in $[N]$. On a branch, a $k$-neighbourhood consists of successive occurrences of level $k$ with no level smaller than $k$ separating them, maximal with this property. By the forward Ramseyan split theorem [C; see DL, Section 3.2], for $N$ depending only on $\mathcal M$ we can give the tree levels such that in every such neighbourhood the products $f,g$ on any two nonempty intervals with endpoints there satisfy
$$
 fg=f. \tag{3}
$$
This includes $f=g$. It is a property on each branch separately. Call a product between successive $k$-occurrences in a neighbourhood a *hop*. Any product between distinct nodes of the neighbourhood equals its first hop.

Call some edges **elastic**, initially none. Each elastic edge $v\to w$ has a guard $u\to v$, where $u,v$ are unary, $u,v,w$ all have the same level $k$, and the two edges have the same idempotent map $e$. We call $k$ the level of the elastic edge, and protect all three nodes; the triples are disjoint. All nonelastic edges, including the guards, are **rigid**. Deleting the elastic edges partitions the tree into rigid components.

We will ensure uniform bounds $B_k$ with the property
$$
 \begin{gathered}
 \text{every downward path traversing no elastic edge of level at most }k\\
 \text{contains at most }B_k\text{ nodes of level at most }k .
 \end{gathered} \tag{4}
$$
In particular rigid components will have bounded height. We need the intermediate bounds too, not just this last one.

We always prune parts with no retained leaves. A binary node left with one child becomes unary, with the old map on the surviving edge. On each maximal stretch of unprotected unary nodes, excluding the tree root, retain just a node of minimum level and suppress the rest, composing edge maps. If a binary node's child changes from $c$ to a descendant $c'$, precompose the corresponding table argument by $[c:c']$ as it was before suppression, so that the graph stays unchanged. No protected triple is split by these conventions: it survives whole or disappears together with the subtree below it. Suppression preserves (3). Indeed, between retained nodes of level $k$ no smaller level can have been removed without a minimum below $k$ being retained between them: a stretch containing a retained endpoint of level $k$ has minimum $k$. Products between retained nodes are unchanged.

### 5.2. A surgery at one level

Suppose we are at stage $k$, with elastic edges so far only at levels at most $k$. We describe an operation inside one rigid component whenever a downward segment with no level below $k$ contains sufficiently many level-$k$ nodes. All constants here depend only on $K$ and (D).

For every idempotent $e\in\mathcal M$ consider the table on the alphabet $[K]\times\{0,1\}^{[K]}$ defined by
$$
 F_e((\alpha,\beta),(\alpha',\beta'))=\beta(e(\alpha')).
$$
Take a common bound $D$ in (D) for these finitely many tables, and put $n=D+2$, $m=|\mathcal M|$. We can use as threshold for the number of occurrences
$$
 T=10+m+(m+1)\big(3m(n+1)+1\big).
$$

On a path inside a rigid component, protected nodes can only be the initial head of an incoming elastic edge and up to two nodes at the end belonging to an outgoing guard, since the two guard nodes are unary. Discard these if present. In the remaining level-$k$ sequence on the segment consider the list of hops and strike out the first occurrence of every value. At most $m$ entries are struck. With at least $T$ original occurrences, a contiguous unstruck run has length at least $3m(n+1)$. Each hop value there already occurred **before the run** on this very path. Take a value $e$ occurring at least $3(n+1)$ times in the run and choose every third such occurrence until we have $n+1$ starts
$$
 b_0,b_1,\dots,b_n.
$$
By (3) all $[b_i:b_j]$ for $i<j$ equal $e$. Moreover every hop from $b_0$ through $b_n$, and $e$ itself, has occurred on the preceding portion of this same $k$-neighbourhood. There is at least one preceding hop. Each interval from $b_i$ inclusive to $b_{i+1}$ exclusive has a side branch with leaves: the nodes are unprotected, spaced by at least three edges, and after suppression no two successive ordinary nonroot unprotected unary nodes occur.

For $0\le i<n$ let $C_i$ be the nonempty set of leaves below $b_i$ but not below $b_{i+1}$. These are the leaves attached off the selected spine. For $x\in C_i$ let $\alpha(x)$ be its colour at $b_i$ and let $\beta(x)$ be the Boolean function of a colour at $b_{i+1}$ giving the adjacency to $x$ from below $b_{i+1}$. This is defined on **all** colours by the stored maps and the table at the divergence of $x$ from the spine. For $x\in C_i$, $y\in C_j$ with $j\ge i+2$, their adjacency is
$$
 \beta(x)\big(e(\alpha(y))\big),
$$
using $[b_{i+1}:b_j]=e$. In the induced graph on $\bigcup_i C_i$ use the directed flip $F_e$ with these colours. Every arc advances by at most one block. By (D) and $n-1>D$, no vertex of $C_{n-1}$ is reachable from $C_0$. Write $L$ for the reachable set including $C_0$, and $R$ for the rest. We have
$$
 C_0\subseteq L,\quad C_{n-1}\subseteq R,\qquad
 [xy\in E]=\beta(x)\big(e(\alpha(y))\big)\quad (x\in L,\ y\in R). \tag{5}
$$
The last equality holds even for side leaves in the same block or in reversed order, by absence of outgoing arcs from $L$.

Replace the context from $b_0$ inclusive to $b_n$ exclusive, together with all its side branches, by two serial copies of that context. In the upper copy retain only the side leaves of $L$, and in the lower only those of $R$. Keep the original bottom subtree at $b_n$ below the lower copy. More precisely, the end position formerly occupied by $b_n$ in the upper copy is now occupied by a new unary node $u$ (the last edge into this position keeps its map). Follow $u$ by another unary node $v$, then the first node $w$ of the lower copy, corresponding to $b_0$. Give $u,v$ level $k$, as $w$ already has, and give $u\to v$ and $v\to w$ map $e$. Make $v\to w$ elastic and protect the triple. The cut nodes and intervening spine were unprotected, so other guards are copied only in side branches or left outside the surgery. Prune and suppress as above.

**Verification of the represented graph.** Before suppression, the transfer from bottom to top of the replacement is still $e$, by idempotence. The colours reaching the top entrance from $L$ are unchanged. Those from $R$ are also unchanged: every such leaf is in $C_j$ for $j\ge1$, so on reaching $w$ its colour is already $e(\alpha(y))$, fixed by the additional $e$'s. This checks interactions above the replacement. Within either copy there is no change in pair adjacencies, and the lower copy sees the original bottom subtree. Each $x\in L$ lies in $C_i$ with $i\le n-2$, so the transfer from the bottom to its upper $b_{i+1}$ was already $e$ and stays $e$, checking interactions of $L$ with the bottom. For $x\in L\cap C_i$ and $y\in R\cap C_j$, the transfer from lower $b_j$ to upper $b_{i+1}$ is $e$, irrespective of $i,j$, so (5) checks the remaining pairs. Each leaf survives exactly once with its initial colour and any original label.

**Verification of (3).** Consider a branch before suppression. If it exits in the upper copy there is nothing new. Otherwise it traverses the added spine to the lower copy. Compare with the old branch using the corresponding exit of the lower copy, or going all the way through to the bottom. For levels greater than $k$ a neighbourhood cannot cross a level-$k$ node, so each relevant portion already occurred on an old branch. At level $k$ the inserted list of hops, from the top entrance down to $w$, consists entirely of values occurring on the common prefix before $b_0$. Here it matters that all hop values on the selected spine, not just $e$, were seen earlier. Even if the lower copy is left at its very first side branch, that prefix belongs to the old branch being compared and lies in the same $k$-neighbourhood. The enlarged list still satisfies (3), first for hops, hence for products of consecutive hops. At levels $h<k$ there are no new such nodes on the spine. For an interval at level $h$ spanning the insertion, the product up to $b_0$ ends in a hop $f$ of the preceding $k$-neighbourhood: any ancestor of level $h$ must be above that hop. The extra product $e$ is absorbed by $fe=f$. Thus all the corresponding lower-level interval products are unchanged. This proves (3) after surgery, and the suppression rule preserves it.

### 5.3. Termination and the bounds

At each stage $k=1,\dots,N$ continue the surgery while the threshold condition holds in any rigid component. For termination, attach to each rigid component $U$ the pair
$$
 (\text{number of leaves below the root of }U\text{ in the whole tree},
 \ \text{number of binary nodes in }U).
$$
Order pairs lexicographically. The multiset of pairs strictly decreases in the well-founded multiset order: replacing a pair by finitely many strictly smaller ones is a decrease (equivalently sort the corresponding exponents $\omega a+b$ in decreasing order and sum the ordinal terms $\omega^{\omega a+b}$).

Indeed the operated component splits into an upper component with the same leaf count but strictly fewer binary nodes, and a lower component with fewer leaves. For the upper component, some spine branch for the nonempty last block is lost entirely there, and no new binary node is created there. For the lower, the first block is absent. Any downstream component in an offshoot that survives twice is split between two nonempty parts of its old leaf set, so both resulting first coordinates are smaller. If it survives just once its pair cannot increase. Ancestor components keep their pairs. The new guard is unary and no suppression joins components. This proves termination.

At the end of stage $k$, on any path traversing no elastic edge of level at most $k$ there are then no elastic edges at all, since higher levels have not yet been processed. The path is in a single rigid component. There are at most $B_{k-1}$ nodes of level below $k$ by the preceding stages, starting with $B_0=0$. Each of the at most $B_{k-1}+1$ intervening segments has fewer than $T$ occurrences of $k$. We can therefore take
$$
 B_k=B_{k-1}+(B_{k-1}+1)T.
$$
To justify the induction, a surgery at level $k$ preserves (4) for all $h<k$: the extra spine has no level at most $h$ and no earlier elastic edge. On each new branch the sequence of lower levels and their elastic barriers is inherited from an old branch, by projecting to the old exit of the copy used. Pruning and suppression may remove ordinary nodes but cannot remove an earlier elastic barrier on a surviving branch. The same applies in all later stages. This proves (4) simultaneously.

### 5.4. Gap embeddings

We recall the finite-priority tree principle and include a proof of the form needed. Give every node of a finite rooted plane tree a priority in $1,\dots,H$ and a label from a wqo. An embedding is injective, preserves ancestry, least common ancestors and plane order, preserves priorities exactly and increases labels weakly. On a stretched edge, each strictly intermediate target priority must be at least the source **child's** priority. All nodes skipped above the image of the source root, including the target root if skipped, must have priority at least the source root priority. These embeddings compose: a stretched subedge at the second step skips only priorities at least the priority of its lower end, already at least the required threshold.

**Gap principle.** These trees are wqo.

Here is a minimal-bad-sequence proof by induction on the number of priorities. If a bad sequence exists, choose it successively with minimal number of nodes at each position allowing a bad continuation. The set of all proper rooted subtrees starting at a priority-one node of its members is wqo. Indeed such a subtree embeds in its host because the root gap has threshold one. A bad sequence from these subtrees would thin to one with strictly increasing host indices (each bounded group of hosts contributes only finitely many subtrees). Splicing it at the first such host would still be bad by composition with the host inclusions, contradicting minimality.

For a tree, cut at the first priority-one node of each branch, replacing each such subtree by a terminal labelled with that whole subtree and a dedicated tag, giving the terminal priority two. Whenever the removed subtrees belong to the preceding wqo, the resulting prefixes are wqo by induction on priorities $2,\dots,H$, using disjoint tags for ordinary nodes and terminals. An embedding of prefixes lifts to an embedding by inserting the indicated subtree embeddings. The incoming gap at a restored terminal now only has to meet threshold one, and the terminal tags ensure the insertions are in the correct disjoint branches. The root condition also holds, being weaker at a restored root. Thus trees in the sequence with root priority above one cannot form an infinite bad subsequence. For those rooted at one, apply the prefix argument to their individual child trees: every removed subtree is proper in the host. The child trees are therefore wqo, so Higman's lemma for their ordered lists and the wqo of root labels give a comparable pair by matching roots. The root gap in each child embedding supplies the gap on its incoming edge. For $H=1$ the child trees themselves belong to the proper-subtree wqo, giving this last argument directly. This proves the principle.

Now decorate our final representations as follows. Keep the actual split levels, arities, roles in protected triples, incoming edge maps (or a root flag), binary tables and initial leaf colours as finite labels under equality, and the extra leaf labels under $Q$. For each $1\le h\le N$ keep at each node the count of nodes of true level at most $h$ on the branch since the last elastic edge of level at most $h$, including its lower endpoint, or from the root if there was no such edge. These are bounded by (4). These counts too are finite equality labels.

Use the following **artificial priorities** for the gap principle:
* a head $w$ of an elastic edge of level $k$ gets priority $k$;
* any other node at depth $i$ in its rigid component gets priority $N+1+i$, where component roots have depth zero.

The priorities are uniformly bounded by (4). The decorations form a wqo by the finite product and disjoint union rules. The gap principle supplies an embedding between two such decorated trees in any infinite sequence.

Every rigid edge maps to an actual edge. Its child has priority above $N$, so no elastic head can intervene, and the target child image is not such a head. Within the rigid component depths force adjacency: the child depth is exactly the parent depth plus one, with any elastic head itself at depth zero. Incoming maps match. For an elastic edge $v\to w$ of level $k$, no elastic head of level $<k$ intervenes. If $k>1$ the recorded counts at threshold $k-1$ agree at $v,w$, so also at their images. There is no reset between them, hence **no node of true level below $k$** is hidden in the gap. This is automatic for $k=1$. The preceding rigid guard $u\to v$ has matched map $e$. The images of $u,v,w$ lie in a single $k$-neighbourhood, so (3) gives product $e$ over the whole image of the guarded pair, as required.

For every binary node, paths down from either of its children to leaves are therefore product-preserving: they decompose into ordinary rigid edges and guarded pairs, since no such child can be the middle $v$ of a guard with unary parent $u$. The binary node's outgoing edges themselves are rigid. Thus each matched leaf pair has the same colours at the children of its matched least common ancestor, in the correct order. The equal table verifies adjacency and nonadjacency. The leaf labels increase in $Q$. This proves Proposition 5. $\square$

By Lemma 1 and Proposition 4, hypothesis (P) gives both assumptions of Proposition 5. This proves the theorem.

## 6. An induced-obstruction formulation

The proof also characterizes the hereditary graph classes in the theorem by two explicit families of forbidden induced graphs. Such a class excludes all Brignall–Cocks patterns of some fixed size. In addition, for each fixed alphabet size it excludes all sufficiently long graphs of the form (1), with arbitrary Boolean decoder on that alphabet. To check this second condition, a directed shortest path gives (1); conversely, (1) realizes a directed shortest path from its first to its last vertex for its own decoder, since its only forward arcs go one step. On a fixed alphabet there are finitely many decoders, so this is precisely (D). Proposition 4 uses (P) only through pattern-freeness and (D), and Proposition 5 then gives the full labelled conclusion. The reverse implications are Lemmas 1 and 2. This is a scale-dependent obstruction criterion, not a single finite forbidden list; compare the question after Question 1.6 of [DMT].

## References

* [OPZ] D. Oudrar, M. Pouzet and I. Zaguia, [Minimal prime ages, words and permutation graphs](https://arxiv.org/abs/2206.01557), 2022, abstract and introduction.
* [DMT] J. Duron, N. Mählmann and S. Toruńczyk, [Hereditary 2-WQO Graph Classes Have Bounded Clique-Width](https://arxiv.org/abs/2607.10939v2), 2026. See especially Theorem 2.2, Definitions 3.1–3.2 and Lemma 5.1.
* [DL] M. Dumas and A. Lopez, [Well-Quasi-Ordered Classes of Bounded Clique-Width](https://doi.org/10.4230/LIPIcs.LICS.2026.38), LICS 2026; [full text](https://arxiv.org/abs/2601.18571v3). See Theorems 5–6 and Sections 3–6.
* [OS] S. Oum and P. Seymour, [Approximating clique-width and branch-width](https://doi.org/10.1016/j.jctb.2005.10.006), J. Combin. Theory Ser. B 96 (2006), 514–528.
* [C] T. Colcombet, [A Combinatorial Theorem for Trees](https://doi.org/10.1007/978-3-540-73420-8_77), ICALP 2007, 901–912.
* For background on the tree principle in Section 5.4, see N. Dershowitz and I. Tzameret, [Gap Embedding for Well-Quasi-Orderings](https://doi.org/10.1016/S1571-0661(04)80846-6).
