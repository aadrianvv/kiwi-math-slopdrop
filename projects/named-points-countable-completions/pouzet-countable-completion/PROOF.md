# From labelled well-quasi-ordering to better-quasi-ordering of countable structures

> **Verification campaign (2026-12):** VERIFIED (internal full read, not formal verification or external peer review) · [Report](../../../review/reports/r284.md)

This addresses [Pouzet–Zaguia, Problem 4](https://arxiv.org/pdf/2112.02633v2#page=3) for finite relational signatures of arity at most two. This argument uses the finite representation from [G] and [B]. The countable tree and transfer arguments below are separate from that finite result.

## 1. Statement

Fix a **finite relational signature of arity at most two**. Embeddings are isomorphisms onto induced substructures. Given a quasi-order $Q$, a $Q$-labelling assigns a member of $Q$ to each vertex, and embeddings must additionally weakly increase these labels at corresponding vertices. A class is **labelled-wqo** if its $Q$-labelled members are well-quasi-ordered for every well-quasi-order $Q$. Define **labelled-bqo** analogously with better-quasi-orders. A class is hereditary if closed under isomorphism and induced substructures.

For a class $\mathcal C$ of finite structures put
$$
 \widehat{\mathcal C}=\{M:|M|\le\aleph_0,\ \operatorname{Age}(M)\subseteq\mathcal C\},
$$
where the age consists of all finite induced substructures up to isomorphism.

**Theorem.** For a hereditary class $\mathcal C$ of finite structures in the given signature, the following are equivalent:

1. Members of $\mathcal C$ with two distinct named vertices are wqo by embeddings respecting the names.
2. $\mathcal C$ is labelled-wqo.
3. $\widehat{\mathcal C}$ is labelled-bqo.
4. $\widehat{\mathcal C}$ is well-behaved, in the bad-array witness sense of Section 2.

This gives the **finite binary signature case of Pouzet's compactness question** [P, p. 515, after Theorem 4.2]. The original 1985 question assumes the finite class preserves **bqo** under all bqo labellings, and asks whether its countable completion is bqo, or at least wqo. We obtain the stronger witness conclusion under hypothesis 1.

A different formulation, also covered here for finite binary signatures, is attributed to [P] in [T, Section 11, Definition 12 and Conjecture 2]. In that formulation $\mathcal C$ is an age, hence hereditary with the joint embedding property, and the conclusion concerns the countable structures of **exactly** that age. Those structures are a subclass of our completion. The terms “infinitely wqo” and “infinitely bqo” in [T, pp. 3–4 and Definition 5] use all wqo and all bqo vertex labels respectively. In [PZ, Sections 1 and 6], “hereditary wqo” likewise means wqo with every wqo of vertex labels, under embeddings increasing those labels; their conjecture in Section 6.2 asks for wqo of the countable completion. No conclusion for arbitrary higher arity, or for merely unlabelled wqo on the finite side, is intended.

In particular this answers the partial-order question recorded in [M, Remark 8.5]. For [P] and [M] no heredity assumption on the given finite class is needed. Indeed one can restrict the finite family to its largest hereditary subclass, the finite members all of whose restrictions are in the family, without changing the completion. Finite antichains of labels are bqo, so in particular the two named points can be distinguished from each other and the rest by three labels.

The finite implication $1\Rightarrow2$ is [B]. The implication $2\Rightarrow1$ follows using the same three labels. Section 2 gives $4\Rightarrow3$, and $3\Rightarrow1$ holds since the finite members belong to the completion and bqo implies wqo. We prove $1\Rightarrow4$. The main difficulty is that compactness applied to finite decomposition trees does **not** give ordinary rooted trees of height at most $\omega$ in the limit. The countable limit can have non-well-ordered predecessor chains and intervals with infinitely many changes of priority. Sections 3 and 4 address these issues without assuming a gap theorem for such trees.

## 2. Two witness theorems

We use the conventions of [M, Definitions 2.2, 2.10, 2.14 and 2.16]. An array in $Q$ is a continuous map from the infinite subsets of an infinite $A\subseteq\mathbb N$, in the topology on their increasing enumerations, to $Q$ with the discrete topology. It is bad if
$$
 f(X)\not\le f(X\setminus\{\min X\})
$$
for every infinite $X\subseteq A$. A quasi-order is bqo if it has no bad array. In particular bqo implies wqo by using the first element of $X$ to index any proposed bad sequence. We use infinite Ramsey thinning for finitely many continuous tests on infinite subsets (Galvin–Prikry). It follows, for example, that in a bad array of pairs, compared coordinatewise, one can restrict to an infinite subset on which one fixed coordinate is bad throughout. Finite exact tags can always be made constant by such a restriction.

For the convention in [T, Definition 5], recall that bqo is equivalently wqo of all countable ordinal words labelled by $Q$, with increasing injections increasing the labels. Indeed [CP, Theorems 3.18–3.19] give the equivalence using all ordinals, and any bad sequence of ordinal words restricts to a bad sequence of countable ones. For each earlier-later pair of words, greedily match positions of the earlier word in order to the least suitable later position strictly beyond all previous matches. By induction the greedy positions are no later than those of any embedding, so this fails at some source position. Keep all such failure positions for the countably many pairs. Close the chosen positions in the words under two rules for every pair: keep the greedy target of a kept position before failure; and for each kept position up to and including failure and each kept target with suitable label earlier than the greedy target (any suitable target at failure), keep a preceding source position whose greedy image is at least that target. Such a witness exists by the greedy rule. Iterating countably many times still keeps only countably many positions. The greedy matches up to failure and the failures themselves persist on restriction by induction, proving the assertion.

An object category here has underlying sets and specified injective maps called embeddings, including identities and closed under composition. Objects are quasi-ordered by existence of an embedding. The category is **well-behaved** if for any quasi-order $Q$ and any bad array of $Q$-labelled objects, there is a restriction to some infinite subset on which there is a bad $Q$-array selecting, at each input, a label of a point in the object at that same input. It follows at once that a well-behaved category is labelled-bqo. When we encode a bad array, one representation for each object suffices. All maps out of the discrete range of the original array are continuous, including maps making fixed choices of representations. No Borel selection theorem for isomorphism types is needed.

We use the following results of Kříž [K], in the forms [M, Theorems 8.1 and 4.9 respectively]:

* Countable linear orders with order embeddings are well-behaved. Here it suffices to restrict the result for $\sigma$-scattered linear orders, since a countable order is a countable union of singletons.
* If $\mathcal O$ is well-behaved with injective maps, the rooted trees of height at most $\omega$ structured by $\mathcal O$ on their child sets are well-behaved. The embeddings preserve and reflect ancestry, preserve meets, and at each node the induced map of child directions is an $\mathcal O$-embedding. A child need not map to an immediate child: its direction is the first child on the path from the image of its parent. We need only countable trees with every node at **finite** depth. The formulation with labels on all strict descendants, constant along a direction, in [M, Definition 4.7] gives this special case by using the individual children as the direction set.

We use the full witness form, not just preservation of bqo, in iterating the argument. Finite exact decorations of points do not change well-behavedness: combine the decoration and the variable label into one label, obtain a bad array of these pairs, and thin to a constant decoration. A finite disjoint union of well-behaved categories with tags is well-behaved by the same thinning argument. In particular an empty direction object can be adjoined as a separate type.

## 3. Countable meet-trees with structured directions

A **meet-tree** is a poset $T$ in which each principal lower set is linearly ordered and every pair has a greatest lower bound $x\wedge y$. The lower elements are ancestors. No well-ordering of predecessor sets is assumed, nor even a root. At $t$, two strict descendants have the same **direction** if their meet is strictly above $t$. This is an equivalence relation by the chain condition. Give the direction set at each node an $\mathcal O$-structure. Embeddings preserve and reflect order, preserve meets and induce $\mathcal O$-embeddings on these direction sets.

**Lemma 1.** If $\mathcal O$ is well-behaved with injective maps, countable meet-trees with directions structured by $\mathcal O$ are well-behaved.

**Proof.** The empty case is harmless. We first specify a category of **blocks**. A block has a nonempty countable linearly ordered spine with a greatest element. At each point of the spine is an $\mathcal O$-object of directions. At each nongreatest point one direction is distinguished as the continuation. At the greatest point none is so distinguished. The underlying set of a block consists of one anchor per spine point and a separate slot for each noncontinuation direction at each point. A block embedding is induced by a spine embedding preserving greatest-point status exactly and, at matched points, $\mathcal O$-embeddings preserving the continuation flag exactly. Anchors follow their points and slots their directions. These maps are injective and compose.

Blocks are well-behaved. Indeed a $Q$-labelled block gives a countable linear order with a label at each point consisting of greatest-point status, its anchor's $Q$-label, and the $\mathcal O$-object with a special fixed label at the continuation and the slot's $Q$-label elsewhere, using disjoint tags. Compare these data componentwise. A comparison of the labelled linear orders gives a block embedding. From a bad array the linear-order theorem thus yields a witnessing bad array of point data. Thin to fix status and the failing coordinate. A bad array of anchor labels already suffices. Otherwise apply well-behavedness of $\mathcal O$ to obtain a witnessing bad array of direction labels. Thinning to one tag rules out the constant continuation label and gives the required bad array of slot labels.

Now enumerate a countable meet-tree $T$. In the whole tree, and then recursively in each remaining piece, take the first enumerated vertex $v$ in that piece and use the chain of its predecessors there, including $v$, as a spine. At every spine point before $v$ the direction towards $v$ is the continuation. Off the spine, the vertices fall into pieces indexed by the noncontinuation slots: a vertex $y$ exits at $w=v\wedge y$ in its direction at $w$. This also covers $w=v$ if $y>v$. Each remaining piece is an entire direction, closed under meets and upward closed within $T$. In particular no directions at its vertices have been lost. The procedure exhausts the vertices after finite depths: on a branch of pieces still containing a given $y$, each spine removes a different vertex with enumeration index at most that of $y$.

Make a rooted tree of the blocks, giving each block one child block at each slot, and also a dummy leaf at each anchor. Structure its child set by the block itself. At a dummy leaf use an empty direction structure. Put the original point labels on their anchor leaves, and give block nodes a distinct constant tag.

An embedding of these rooted structured trees induces the required embedding of $T$ by the maps on spines. In fact spines map in order, and any source piece at a slot maps inside the target piece of the corresponding slot, even if its block node maps several edges down. Two vertices on different exits from one spine have meet at the earlier exit point, or at the common exit point for different directions there. For a spine vertex and an off-spine vertex their meet is the earlier of the spine vertex and the exit point. These rules and the continuation flag verify all meets, ancestry and direction maps, by looking at the first block where the vertices do not continue together. The anchor children map to the specified anchor leaves because these have no further descendants. Thus the original labels increase.

Apply the rooted structured-tree theorem of Section 2 to this height-at-most-$\omega$ encoding of a bad array. A witnessing bad array of labels can be restricted to the anchor tag, the other tag being constant. This proves the lemma. $\square$

## 4. Minimum-preserving embeddings with finitely many priorities

A **binary plane meet-tree** has at most two directions at each node, ordered from left to right. Embeddings preserve these orders as well as ancestry and meets. Give each point a priority in $\{1,\ldots,h\}$, preserved exactly. We require, for every $a<b$,
$$
 \min\{\pi(t):a<t\le b\}
 =
 \min\{\pi(t'):f(a)<t'\le f(b)\}. \tag{1}
$$
These embeddings compose. In particular this is a condition on **all** comparable pairs, not just adjacent vertices in a possibly nondiscrete tree.

**Lemma 2.** For every positive finite $h$, the category of countable binary plane meet-trees with these embeddings is well-behaved.

**Proof.** For $h=1$ use Lemma 1 with the finite direction orders of sizes at most two. This finite category is well-behaved: restrict a bad array to one shape and then to a failing coordinate for the identity comparison on that shape.

Suppose $h>1$. Declare $x,y$ equivalent when neither of the paths
$$
 (x\wedge y,x],\qquad (x\wedge y,y]
$$
contains a point of priority one. Equivalently, for every point $s$ of priority one, $s\le x$ iff $s\le y$. Thus the classes are convex, closed under meets, and any point of priority one in a class must be its minimum. Call these classes components.

Contract the components to a countable meet-tree $U$. More explicitly, associate to a component the set of priority-one ancestors (including the point itself if appropriate) common to its elements. These sets are ordered by inclusion. Predecessors form a chain, since they are initial segments of a chain. Intersections correspond to meets because the common priority-one ancestors of $x,y$ are precisely those of $x\wedge y$. In particular the quotient map preserves meets.

At a component $C$ form a port tree $V_C$. Keep the points in $C$. For each direction $d$ above $C$ in $U$, add one terminal point called a port, representing that direction. Its comparisons, meets and left-right data relative to the other points are obtained by using any representative in that direction in the original tree. To check this, representatives of two different directions have meet in $C$, and a representative and any point in $C$ have meet in $C$, by the quotient meet rule. Representatives of the same direction have meet in a component strictly above $C$. Therefore replacing one representative by another in that direction does not change any meet with a point of $C$ or with another direction's representative, nor the direction used there: the two representatives are together strictly beyond the meet in question. Nor can a representative be below a point of $C$. The resulting tree is a binary plane meet-tree (choose one representative per port and restrict). It is important to keep the ports even at cuts with no next component.

Keep exact tags distinguishing ports and original points, and record the original priority on the latter. Within $V_C$ give ports priority 2 and replace the priority of a possible priority-one minimum by 2, using the old priorities otherwise. The new priorities range from 2 to $h$, so by induction these decorated port trees form a well-behaved category $\mathcal O$ with the minimum rule for those priorities. For any two comparable internal points of $C$, the priorities on their half-open interval are unchanged: that interval excludes a possible priority-one minimum, and every intervening point lies in $C$.

Structure $U$ by these port trees as follows. At each component $C$, add one dummy leaf child for every internal point of $V_C$, in its own new direction. This attachment is legitimate even without immediate successors elsewhere: the predecessors of the new leaf are $C$ and its predecessors, and meets with all old vertices are the corresponding meets with $C$. The direction set now corresponds exactly to the underlying set of $V_C$, with its original directions corresponding to the ports. Use $V_C$ as the $\mathcal O$-structure on that set. As before, dummy leaves have the separately tagged empty direction object. Put variable point labels on the corresponding dummy leaves, with a different constant tag on the component vertices.

Lemma 1 applies to this countable structured meet-tree. Its embeddings induce embeddings of the original trees by the internal-point maps of the port trees. Indeed different components map to different components, and if a point is external to a component in a specified direction, its image is still in the indicated direction of the image component. Taking the component of the original meet, the two vertices are represented there by internal points or by ports (distinct ports if both external). The port tree therefore recovers their meet, comparisons and plane order. The dummy directions force the variable labels to increase. For a comparable pair in the same component, (1) follows from the port-tree embedding. For a comparable pair in different components the minimum on both sides is one. Hence a bad array would yield a bad array of the structured trees, and then a witnessing bad array of original point labels, exactly as in Lemma 1. This proves the induction. $\square$

## 5. Guarded finite representations

Here is the finite input we use, recording its details to make clear what has to survive compactness. By [G, Proposition 5 and Section 5, especially 5.1–5.3] and the transfer in [B, Sections 2–5], hypothesis 1 supplies the following representations of all nonempty members of $\mathcal C$. They use a fixed finite palette $[K]$, a fixed number $N$ of levels and fixed finite bounds $B_1,\ldots,B_N$, depending just on $\mathcal C$. The representation is a finite rooted plane tree, with unary or binary nonleaves. Its leaves are the vertices.

* Each leaf has a starting colour; each edge has a map $[K]\to[K]$ taking colours upward. For $a\le b$ let $[a:b]$ be the product of the edge maps from $a$ to $b$ in downward path order (acting upward), with empty product the identity. Thus $[a:b][b:c]=[a:c]$. A binary node has a finite table: on a pair of leaves separated there, apply it to the colours transported to its left and right **children**. The output gives all binary relation bits in both directions. Unary and diagonal data are separate finite leaf marks.
* Each node has a true level in $\{1,\ldots,N\}$. On one branch, consecutive occurrences of level $k$ with no smaller level between them belong to one $k$-neighbourhood. For products $f,g$ on any nonempty intervals with endpoints in the same such neighbourhood,
$$
 fg=f. \tag{2}
$$
In particular, for $u<v<w$ all of level $k$ with no level below $k$ between $u,w$, $[u:v][v:w]=[u:v]$.
* Some edges are elastic. Each has a disjoint protected triple $u\to v\to w$ with $u,v$ unary, the three nodes of one true level $k$, and the two edges carrying the same idempotent map. Here $v\to w$ is the elastic edge of level $k$, $u\to v$ its rigid guard. All nonelastic edges are rigid. We call $v$ a middle node. In particular edges leaving binary vertices are rigid and their children are not middle nodes.
* On every downward path crossing no elastic edge of level at most $k$, at most $B_k$ nodes have true level at most $k$.

Use priority $\pi(w)=k$ at the lower end of each elastic edge of level $k$, and priority $N+1$ elsewhere. Include finite equality marks for the true levels, triple roles, arities, incoming maps (with a root flag), starting colours, vertex data and tables. Also include the following finite equality marks:

* depth in the rigid component, starting at zero at the root or at a lower end of an elastic edge;
* for $1\le k\le N$, the number $c_k(t)$ of nodes of true level at most $k$ since the last elastic edge of level at most $k$ on the way to $t$, including its lower end and $t$ as applicable, or counting from the root if there was no reset.

Depth is bounded by the last path bound at $N$, and the counts are bounded by the respective path bounds. Across any interval $(a,b]$ having no elastic head of level at most $k$, $c_k(b)-c_k(a)$ counts the nodes of true level at most $k$ in that interval.

## 6. Passing to countable structures

For each nonempty $M\in\widehat{\mathcal C}$ we obtain a **countable** binary plane meet-tree with the finite marks above, designated leaves for the elements of $M$, and products $[a:b]$ assigned on all comparable pairs. We mean a countable model of the common first-order theory of the finite representations, not a claim that every interval has finite graph length.

Use a language for the tree order, meet, plane order of incomparable nodes, finite marks and the finitely many possible values of the product on comparable pairs. Use a constant for each vertex of $M$ and require these constants to be distinct leaves of the right vertex data, with each pair giving the correct table output at the meet, using the products from the children of the meet down to the two leaves. These requirements are first-order; in particular child is definable from the order. Include all sentences true in the finite representations. Every finite part is satisfied by the representation on a sufficiently large finite nonempty subset of $M$. Compactness and downward Löwenheim–Skolem give the asserted model. For finite $M$ its finite representation works directly. No claim is made that every leaf is designated.

The binary plane meet-tree conditions, including at most two directions, are first-order. The product law, the special three-endpoint identity in (2), the guard rules, and the fixed bounds and count rules of Section 5 persist. For each of the finitely many levels, every nonempty set of elastic heads of that level on a specified interval $(a,b]$ has a first and a last one: this too is a first-order assertion true of the finite representations. For an interval without elastic heads the rigid depth difference is its length: for each possible difference the assertion of a chain of precisely that finite length exhausting the interval is first-order. We shall not need products over infinite intervals to be defined by an infinite composition.

**Lemma 3 (transfer).** Suppose $f$ is a binary plane meet-tree embedding between two such countable representations, preserving the finite marks and priorities and satisfying (1). For $a\le b$ with neither endpoint a middle node,
$$
 [f(a):f(b)]=[a:b]. \tag{3}
$$

**Proof.** There is nothing to show for equal endpoints. A rigid edge maps to a rigid edge, even if an endpoint is a middle node: (1) gives an interval without elastic heads and the depth difference is one. The incoming maps match. This proves (3) for all intervals without elastic heads by their bounded finite length.

Induct downwards on $k$ from $N$ to 1, proving (3) for intervals whose minimum priority on $(a,b]$ is $k$, assuming it for larger minima. No elastic head of level less than $k$ occurs on $(a,b]$. By the bound for $k-1$ there are only boundedly many points of true level less than $k$ in the interior (none when $k=1$). None is a middle node: its immediate successor on this path would then be an elastic head of that smaller level. Cut the interval at those points. It suffices by the product law to treat each piece $[s,t]$, which has no internal point of smaller true level. If it has no elastic head of level $k$ in $(s,t]$, use induction.

Otherwise take the first and last elastic heads $w,w'$ of level $k$ in $(s,t]$, possibly equal. The triple $u,v,w$ of the first lies in $[s,t]$, since $s$ is not a middle node. The two outer intervals $[s,u]$ and $[w',t]$ are empty in edge length or have minimum priority greater than $k$ on their half-open versions, and have no middle endpoints. Their products are thus preserved. It remains to compare $[u:w']$ with its image.

The three points $u<v<w'$ have true level $k$, with no smaller level between them. The same holds for their images: there is no smaller elastic head by (1), and for $k>1$ the count $c_{k-1}$ agrees at $u,w'$ and hence at their images, so there is no smaller true level either. For $k=1$ this is automatic. In both trees (2) therefore reduces the product of the whole middle interval to that of its first guard $u\to v$, respectively $f(u)\to f(v)$. Those rigid-edge maps agree. This proves (3) and completes the induction. $\square$

The leaf map of such an embedding is consequently an induced embedding on the designated vertices, provided it sends designated leaves to designated leaves. Indeed the meet of two leaves and the order of its two directions are preserved. The two edges out of their meet map to actual child edges, by rigidity. The children and the leaves are not middle nodes, so (3) gives the correct transported child colours. The matched table gives all binary data, and the individual vertex marks give the remaining data.

## 7. Conclusion

Let $Q$ be any quasi-order and suppose there is a bad array of $Q$-labelled members of $\widehat{\mathcal C}$. Thin to fix any nullary data and to exclude the empty structure (a constant empty structure cannot form a bad array). Choose the countable representations of Section 6, marking the designated leaves with the original $Q$-labels and all other nodes with a disjoint constant tag. Retain the finite equality marks. By Lemma 3 a comparison under the minimum-preserving embeddings of Lemma 2 would yield a labelled induced embedding of the represented structures. The array of decorated trees is thus bad.

Apply Lemma 2 with $h=N+1$. Its witnessing bad array can be restricted to a constant tag; the tag on nondesignated vertices cannot be the answer since its value is constant. We therefore have a bad array of $Q$-labels, each selected at a vertex of the corresponding original structure, as required for well-behavedness. This proves the theorem. $\square$

## Sources and dependencies

* [P] M. Pouzet, *Applications of Well Quasi-Ordering and Better Quasi-Ordering*, in I. Rival (ed.), [Graphs and Order](https://link.springer.com/book/10.1007/978-94-009-5315-4?page=2), 1985, 503–519. See p. 515 of the [chapter text](https://www.researchgate.net/publication/268991432_Applications_of_Well_Quasi-Ordering_and_Better_Quasi-Ordering), immediately after Theorem 4.2.
* [T] S. Thomassé, [On Better-Quasi-Ordering Countable Series-Parallel Orders](https://perso.ens-lyon.fr/stephan.thomasse/liste/better.pdf#page=12), Sections 2, 5 and 11, particularly Conjecture 2. Compare the countable series-parallel case proved there.
* [PZ] M. Pouzet and I. Zaguia, [Hereditary classes of ordered sets of width at most two](https://arxiv.org/pdf/2112.02633#page=30), Sections 1 and 6.2. Their unlabelled finite wqo versus bqo question is distinct.
* [M] G. McKay, [On better-quasi-ordering classes of partial orders](https://arxiv.org/pdf/1408.0315), Definitions 2.2, 2.10, 2.14, 2.16 and 4.7; Theorems 4.9 and 8.1; Remark 8.5. We give the spine argument in Section 3 for the particular structured categories needed here, not assuming those categories consist of partial orders.
* [CP] R. Carroy and Y. Pequignot, [Well, Better and In-Between](https://math.i-learn.unito.it/pluginfile.php/153132/mod_resource/content/1/WBAndInBetween.pdf#page=15), Lemma 3.17 and Theorems 3.18–3.19, on the ordinal-word formulation.
* [K] I. Kříž, [Proving a witness lemma in better-quasiordering theory: the method of “extensions”](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/proving-a-witness-lemma-in-betterquasiordering-theory-the-method-of-extensions/AD5D6506AA5B32748667B36768767DA0), *Math. Proc. Cambridge Philos. Soc.* **106** (1989), 253–262. The two inputs are specified in Section 2.
* [G] [Two distinguished vertices suffice for labelled well-quasi-ordering of hereditary graph classes](../pouzet-two-named-vertices/PROOF.md), especially Sections 5.1–5.3.
* [B] [Two constants and labelled well-quasi-ordering for finite binary signatures](../pouzet-two-named-vertices/BINARY.md), especially Section 5. The finite input depends on these two companion arguments; the finite gap principle of [G, Section 5.4] alone would not give the countable result.
