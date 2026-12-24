# Plane binary phylogeny with the order alone retained

Companion to the [named plane-binary theorem](csp-plane-binary-named.md). It is important not to replace a union of pp orbits by a pp relation without proof. We give a separate sorted-triplet argument.

Let $P=(D;C,<)$ be the generic plane binary leaf structure, with the convex order $<$; $C(x;y,z)$ allows $y=z\ne x$. Write $G=\operatorname{Aut}(P)$. For each increasing triple $a<b<c$ put
$$L(a,b,c)\iff C(a;b,c),\qquad R(a,b,c)\iff C(c;a,b),$$
with both relations false off increasing triples.

**Theorem.** For any finite-signature parameter-free FO reduct $A$ of $P$ for which $H=\operatorname{Aut}(A)$ preserves $<$, the CSP is in P or NP-complete. In particular this applies if just the order is named. No pp-definability of $C$ is presumed.

## 1. The order-preserving group interval

**Lemma.** The only closed groups $G\subseteq H\subseteq\operatorname{Aut}(D;<)$ are the endpoints.

Here are details to account for cuts in the countable dense order. Each distinct pair $a<b$ defines a node $n$ via its convex cluster
$$U_n=\{x:\neg C(x;a,b)\},$$
with two ordered child sets $U_n^0=\{x:C(b;a,x)\}$ and $U_n^1=\{x:C(a;b,x)\}$. These partition the cluster. All node statements follow in the finite leaf diagrams including the defining leaves, so choices of a defining pair at the same node give identical sets. A pair defines exactly this node iff its leaves lie in the two different children. Each node has three cuts in the order completion, denoted $\ell_n,m_n,r_n$: the lower boundary, the middle between the two children, and the upper boundary. They are proper finite cuts, not realized order points, since one can insert new leaves on either side of any given leaf within its own region (including either exterior region) by finite extension. Both exterior regions are nonempty. The cuts of different nodes are all distinct. For nested nodes, insert extra leaves on both sides of the inner cluster within the same outer child, by inserting branches on the intervening edge of the finite skeleton. For disjoint clusters insert a leaf between them outside both. These witnesses give strict separation in the completion. Transitivity on increasing pairs implies transitivity on nodes.

For a finite parameter set $E$ consider the finitely many completion cuts belonging to nodes defined by pairs in $E$. Together with the parameters themselves they divide $D\setminus E$ into intervals on each of which $G_{(E)}$ is transitive: order position and the child or exterior status at every such node determine every old triple over $E$. Consequently any non-realized proper cut fixed by $G_{(E)}$ must be one of this finite list. The order is dense without endpoints by finite extension.

Suppose $H$ is not highly transitive on **increasing** tuples. At the first failure, the stabilizer of an increasing tuple $E$ fails to act transitively in the last gap after that tuple. An orbit therein is a nonempty proper finite union of the intervals just described. The finite nonempty set of its interior boundary cuts in that gap is invariant and hence fixed pointwise by $H_{(E)}$, since it acts increasingly. Choose such a cut $c$. It has one of the three specified types at a unique node $n$ defined by two leaves of $E$. By $G$-transport we have such a witness at every node with the same cut type.

Take $h\in H$, extended to the completion as an increasing bijection. Then $h(c)$ is fixed by $H_{(hE)}$ and so is a boundary or middle cut of a unique node $n'$. We show that $h$ takes **every** pair defining $n$ to a pair defining $n'$. Fix $x\in U_n^0,y\in U_n^1$. Around $x,y$ choose small open order intervals inside the respective children, whose images under $h$ each lie entirely in a single region of the $n'$ cuts. This is possible since no such cut is realized. Also choose a bounded interval containing $U_{n'}$, and a larger old cluster in the source containing $U_n$ and both inverse images of the endpoints of that bounded interval. Such a cluster exists by taking the common ancestor of finitely many leaves including the defining pair.

We may realize a new copy $E'$ of the old ordered diagram $E$ in which the same indicated node is literally $n$, its two child portions are inside the chosen small intervals about $x,y$, and all other leaves are outside that larger source cluster. Indeed put the two finite child diagrams in small subtrees near $x,y$ by finite extension, retaining their split at $n$. For the exterior context replace the whole indicated $n$-block of the original pattern by the larger source cluster as a single block; graft its successive ancestor side subtrees above that cluster, on their specified sides. Restriction to the new copies of the labels of $E$ recovers the original plane diagram. Formally all these grafts may first be made over the finitely many defining leaves and interval endpoints; the extension property realizes them on those anchors. Thus some $g\in G$ takes $E$ to $E'$ and fixes $c$.

Now $h(c)$ is fixed by $H_{(hE')}$, so $hE'$ contains two leaves defining $n'$ by uniqueness of the cut's node. They cannot come from exterior-context leaves, all mapped outside $U_{n'}$. They must therefore come one from each small interval around $x,y$, because the images of the individual intervals do not cross any $n'$ cut. Thus $h(x)$ and $h(y)$ occupy the two different children at $n'$, as required.

For a resolved triple, the two pairs involving its outgroup define the same node. Their images therefore define the same node, giving the same outgroup in the binary tree. So $h$ preserves $C$. This proves $H=G$. If instead $H$ is transitive on all increasing tuples, closedness gives the full order group, as asserted.

## 2. Reduction to sorted predicates

Use unary pattern avoidance as in [the valence proof](csp-phylogeny-valence.md) §2 with the ordered homogeneous source. If some finite old pattern is avoidable, canonize the avoiding endomorphism on pairs and triples over arbitrarily large finite copies by the ordered binary leaf Ramsey theorem [Bodirsky–Jonsson–Pham, Theorem 9](https://arxiv.org/pdf/1503.07310#page=12). Specifically take a finite Ramsey witness for the required common copy, use a single avoiding endomorphism on it, and colour ordered old pair and triple embeddings by their old image types including equality. Iterate for the finite list of shapes. One table recurs for unbounded universal finite sizes.

Increasing pairs then all collapse (a constant endomorphism), or their images are consistently increasing or decreasing. In the latter cases the two old increasing triple shapes $L,R$ map to two output shapes, read in **output** order. If both shapes occur, this bijection of shapes together with the fixed order direction is onto every finite old plane type. To justify that last assertion without postulating a tree transformation, fix the tuple length and note that the induced map on the finite set of old injective labelled tuple types is injective: recover the entire input order, and on each triple recover the old shape. It is thus surjective, contradicting pattern avoidance. If only one output shape occurs, each finite image is an ordered comb. An infinite comb with that orientation and order type $\mathbb Q$ embeds into $P$ by universality. Its induced same-signature predicates are temporal, since the old diagram is determined by the order and repetitions. Every finite source maps to this copy, hence so does the whole template by the orbit-tree compactness argument of the valence proof. The reverse homomorphism is inclusion, and the temporal dichotomy applies.

Without avoidance, the template is a model-complete core with pp orbits by the valence proof. The full order group case in §1 gives a temporal language. In the remaining case $H=G$ we can name $<,L,R$ since each is one orbit. We prove the requisite all-arity result with those names alone. Conversely the names already give local old embeddings for all endomorphisms. The pinned hard alternative and the pseudo-Siggers operation $s$ with old post-embeddings therefore apply exactly as in the named plane proof §1.

We may use *directed* outgroup tests with an unsorted close pair, including repetitions. For example $x$ exterior below $y,z$ is pp: require $L(x,p,q)$ for some $p<y,z<q$. This is sufficient by convexity and necessary by extending the clade of $y,z$ slightly on both sides, keeping $x$ exterior (for $y=z$ enlarge that one leaf). Reverse the order for exterior above. This does not assert an unoriented outgroup test.

## 3. Directed root truth tables despite the missing mixed outgroup test

The old directed word sets $S(R_0)$ of [the named plane proof](csp-plane-binary-named.md) are used for nonempty parameter-free pp relations $R_0$. The uniform root digit map on a full product box cannot just be assumed: a comparison to the opposite cell may have inconsistent directions across lanes. Use a common finite sequence of margins instead.

Take two separated large plane clades, left and right. Choose a point $p$ first in the left clade and $q$ last in the right clade among the sampled points. Let $p_t$ and $q_t$ run through long strictly increasing lists in the interiors of the two clades respectively. Prearrange that between any successive $p_t,p_{t+1}$, and likewise between successive $q_t,q_{t+1}$, a full finite plane subtree can accommodate every catalogue witness. The output pair $s(p,\ldots,p),s(q,\ldots,q)$ defines an old node $n$. By strict order all outputs on inputs strictly between $p,q$ are in its cluster. For each $t$ record a Boolean table on the 64 words, reading the child digit of $s$ at $n$ when each lane uses $p_t$ for 0 or $q_t$ for 1. The two constant inputs give the two expected digits, since the diagonal map is an old embedding.

Choose two indices $t<t'$ with identical whole tables by finite pigeonhole. At every word the same digit now holds throughout the corresponding product of the open margins $(p_t,p_{t'})$ and $(q_t,q_{t'})$: each column strictly lies between the two test columns in every slot. The common digit function is monotone since comparable words may use pairwise strictly ordered representatives even on unchanged digits. It is not a projection: both Siggers word lists on the common two margins span node $n$ by their diagonal sublists. A projection onto the same slot would induce inequivalent partitions of the two word-image lists indexed by the variable triples, since they read different variables, contrary to their agreement under old embeddings. Thus §1 of the named plane proof applies: a minimal true support restriction gives AND or OR, with fixed slots supplied by whole witnesses in one margin. The root tables therefore have a common Horn or dual-Horn test.

## 4. Ordered dominance without mixed outgroups

For any $k$-ary polymorphism $f$ and any prescribed sufficiently rich finite plane trees there are thinner products, retaining any required finite size, on which the output type of a list injective in one selected lane $j$ is exactly that lane's plane type. The other lanes may repeat entries.

First, on independent finite copies of a large target plane diagram, make the comparison of $f(a),f(b)$ depend only on the coordinate comparison signs whenever $a_i\ne b_i$ in every slot. For each sign pattern colour products of increasing pair embeddings in the ordered factors, reversing the two entries exactly in the specified lanes, by output comparison or equality. The ordered binary leaf Ramsey theorem supplies simultaneous homogeneity on a product of copies: for each pattern use the independent product of the finite Ramsey statements by vector colouring against all fixed embeddings in the other factors, then iterate over the finitely many patterns. This only needs pair Ramsey in each factor. Target heights can be chosen in advance, with arbitrary finite plane diagrams contained in sufficiently tall full binary trees.

The resulting strict-input comparison rule obeys the elementary finite Arrow argument. Write $S=\{i:a_i<b_i\}$. No $S$ yields a tie: otherwise its complement ties as well; use three columns $a,b,c$ with $a_i<c_i<b_i$ on $S$ and $b_i<a_i<c_i$ elsewhere. The two ties contradict strict increase from $a$ to $c$. Call $S$ winning when $f(a)<f(b)$. Exactly one of a set and its complement wins, and the full set wins. If $S,T$ win, prescribe the orders of $a,b,c$ by
$$
\begin{array}{c|c}
S\cap T & a<b<c\\
S\setminus T & c<a<b\\
T\setminus S & b<c<a\\
\text{outside }S\cup T & c<b<a .
\end{array}
$$
The first two comparisons $a,b$ and $b,c$ have winning coalitions $S,T$, and $a,c$ has coalition $S\cap T$. Thus the winners are closed under intersection and constitute a principal ultrafilter at some slot $j$.

We specify the finite spare points used to pass from this rule to entire diagrams. Reserve in each factor an interior finite tree of the required height with extra leaves immediately below and above each of its leaves, created by expanding that leaf to a small ordered tree. Call the original leaves and those extra leaves the primary points. Include, before Ramsey thinning, an additional unused point strictly between every consecutive two primary points. The target may also include copies of both sorted three-leaf types. For any two columns of primary points with distinct $j$ entries, an intermediate column using a spare point between the two $j$ entries and avoiding the two entries of each other lane extends the dictator comparison to this pair, even if other lanes coincide.

On a list from the original selected leaves, suppose the $j$ entries of three columns are $a<b<c$ with $a$ the outgroup. In that lane take as auxiliary entries $a'$ just above $a$, $b'$ just below $b$, $c'$ just above $c$, using their extra leaves. They still have left outgroup and $a<a'<b'<b<c<c'$. In every other lane choose any three primary points with the same sorted left outgroup. The three auxiliary outputs have left outgroup. By the extended comparison rule their first output lies above the original first one and their close pair brackets the two other original outputs. Convexity gives the original left outgroup. The reflected construction handles right outgroup. This proves the desired dominance including arbitrary repetitions in all nondominant slots.

## 5. Modified gap law and contradiction using only ordered triples

Use §3 of the named plane proof, assuming failure to impose some admitted injective projected type on the left part of an admitted word. Make all boxes sufficiently tall with extra room for sentinel leaves. The gap law has the identical hypotheses: for a box $X$ dominated by $j$, $x_j$ is exterior below $X_j$, every other $x_i$ exterior above $X_i$, and $z_i$ exterior above $X_i$ in all lanes. We claim $s(x)<s(z)$.

If not, choose $a$ and $Y$ as there: $a_j$ exterior above $X_j$ but below $z_j$, $Y_j=X_j$, and for $i\ne j$ put $a_i$ strictly between $X_i$ and both $x_i,z_i$ with $Y_i$ a large clade above everything. Then for any $u\in\prod X_i$ and $v\in\prod Y_i$,
$$s(u)<s(a)<s(z)\le s(x)<s(v)$$
by order alone. In each $X_i,Y_i$ choose an interior full subtree tall enough for the corresponding witness, with a lower and upper sentinel exterior to this subtree **within the box**; use the same interior tree in the shared lane. In each lane the upper $X$ sentinel is exterior above all its used lower-part points. The column of these sentinels therefore has output exterior above every pair of lower outputs by the directed outgroup tests, and it is below every upper output by the displayed inequality. Convexity makes every upper output outgroup to each lower pair. The lower $Y$ sentinels give the opposite conclusion. Thus the two output groups are genuinely separated, without invoking an outgroup comparison mixing left and right directions. Place the arbitrary extending witness in the shared lane's interior and the split witnesses elsewhere. As before this gives the forbidden imposition by dominance. This proves the gap law.

The first paragraph of the named plane proof §4 now applies unchanged: by the two Siggers words a dominant slot cannot occupy the furthest right of mutually separated cones. Choose a box in a clade $I$ with dominant lane $j$ and another inside a later clade $J$ with its $j$th input furthest right, hence with dominant lane $k\ne j$.

Use the following precise plane arrangement. In increasing order take points and clades
$$l<I<t<p<u<v<w<J<q<h.$$
At the root separate the final leaf $h$ from everything else. In the remaining left subtree separate the prefix through $t$ from the suffix beginning at $p$. Within the suffix make $u,v$ a cherry, with $w$ outside that cherry. Both $I,J$ are disjoint clades sufficiently tall for the chosen boxes. Define three columns $Y,Z,X$ by
$$
\begin{array}{c|ccc}
 & Y & Z & X\\ \hline
 j & l & v & h\\
 k & u & v & w\\
 i\notin\{j,k\} & u & v & h .
\end{array}
$$
In every lane this is an increasing triple with right outgroup, hence so is its output. The constant columns $\bar t,\bar p,\bar q$ have increasing left outgroup. Yet
$$s(Y)<s(\bar t)<s(\bar p)<s(Z)<s(X)<s(\bar q).$$
The first strict inequality is the $I$ gap law, the last is the $J$ gap law, and the three internal comparisons are coordinatewise strict. Thus $s(Z),s(X)$ lie in the interval of the close pair $s(\bar p),s(\bar q)$ with $s(Y)$ below the exterior $s(\bar t)$. This makes $s(Y)$ the outgroup, a contradiction.

Both child impositions follow, the other by reversing the order convention and interchanging the sorted tests. The grouped Siggers patch, induction for forced ties, and contraction algorithm of the named plane proof §§5–6 apply literally: all lanes there separate the two parts in the same order, so the directed outgroup tests suffice for both sides, including repetitions. Together with §§1–2 this proves the theorem.

## 6. Why the weaker pp assumption matters

In the language $<,L,R$ the mixed predicate $C$ is not automatically pp. On the square of any finite plane tree define a map recursively. A singleton gives one leaf. Otherwise organize ordered pairs into three blocks by the sum of their two root child digits, in order $0,1,2$, arranging those three blocks by any ordered binary tree. In the diagonal cells $00,11$ recurse on the corresponding child square. In the middle block identify the two cells $01$ and $10$ by swapping lanes to put the lower digit first, then use the plane lexicographic graft of those two child trees (replace each first leaf by a copy of the second tree).

This map preserves the strict order on coordinatewise strictly increasing pairs: digit sums are monotone, a tie forces equality of both digits, and within the cell use induction or the lexicographic order. On a coordinatewise increasing triple with common sorted outgroup, the two close entries have the same input cell. If all entries have the same cell the induction or fixed lexicographic graft preserves the sorted type; otherwise the outgroup has a different digit sum by coordinatewise monotonicity. Hence both sorted predicates are preserved. Every pair $(a,b),(b,a)$ collapses, by recursion down to its first common split. Were there a pp definition of $C$, take distinct $a,b$ and the two true tuples $(a,b,b),(b,a,a)$, together with all witnesses of this definition. Apply the construction to their finite induced plane tree and embed the resulting diagram back in $P$. The combined witnesses would certify $C$ on three equal entries, a contradiction. The weaker sorted hypothesis therefore cannot simply be replaced by the stronger named assumption.