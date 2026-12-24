# Labelled well-quasi-ordering from monadic NIP in finite homogeneous signatures

Research draft. Proposed proof, pending independent review.

## 1. Statement

**Theorem.** Let $M$ be countably infinite and homogeneous in a finite relational language of arbitrary arity. If $\operatorname{Th}(M)$ is monadically NIP, then for every well-quasi-order $Q$, the finite induced substructures of $M$ with arbitrary $Q$-labels on the elements are well-quasi-ordered by induced embeddings weakly increasing the labels.

In particular this proves the positive wqo implication $1\Rightarrow3$ of [BL, Conjecture 1] for finite relational signatures. Together with the growth result [H] it gives the direction from at most exponential growth to wqo in Macpherson [M, Question 2.2.7(3)] in these signatures. The converse with **no labels** is not asserted here. We work in the given homogeneous presentation: unlike orbit growth, the embedding relation on finite substructures is not in general invariant under changing the language by first-order definitions.

This proof uses two companion arguments, both proposed proofs: the tuple-palette decomposition in [H, Sections 2–4] and the guarded tree construction in [G, Proposition 5, Sections 5.1–5.4]. We replace the latter's splitting step completely. In higher arity one cannot simply test pairs for an arc of a directed flip. Instead an atom witnessing a failed placement involves boundedly many leaves. A finite extension lemma, using the **corrected** endless version of indiscernible triviality, rules out simultaneous failure on the two sides.

We write $r\ge2$ for an upper bound on relation arities. Homogeneity gives quantifier elimination in this finite language. Thus to test indiscernibility over any parameters it suffices to compare all atomic diagrams on increasing sublists of length up to $r$. A finite list is called indiscernible when the same increasing-sublist criterion holds. Mutual indiscernibility over a tuple $P$ means that each list is indiscernible over $P$ together with all entries of the other list.

## 2. A finite two-sided extension obstruction

**Lemma 1.** There is $s\ge2$ such that the following cannot occur in $M$:

* Two lists of tuples
$$
 A_{-s},\ldots,A_{-1},A_0,\qquad B_0,B_1,\ldots,B_s
$$
mutually indiscernible over a tuple $P$, where the lengths of members of each list and of $P$ are at most $2r$.
* A singleton $x$ such that $A_{-1}$ and $A_0$ differ on an atom over $x,B_0,P$, and $B_0$ and $B_1$ differ on an atom over $x,A_0,P$.

**Proof.** Suppose there are such examples for arbitrarily large $s$. Fix the lengths and atomic patterns, including their truth values, on an unbounded subsequence. The four distinguished terms may be moved to adjacent positions near the middles of their respective lists, still keeping the witnesses. Indeed the map on the four tuples to these new positions, fixing $P$, is a partial isomorphism by mutual indiscernibility. Extend it by homogeneity and use the image of $x$. This move concerns only the four marked terms and $P$; the two long lists stay in place.

Thus by compactness in a model of $\operatorname{Th}(M)$ we get two mutually indiscernible sequences over $P$, now both indexed by $\mathbb Z$, and the same two witnessed changes. By corrected [BL, Theorem 1.1(6), Definition 3.8 and Appendix A.1], endless indiscernible triviality holds, as does dp-minimality. The first sequence is indiscernible over $P$ and the entire second sequence. It fails indiscernibility over those parameters together with $x$. Therefore it is not indiscernible over $x$ **alone**: otherwise it would be indiscernible over each individual parameter and hence jointly. The same applies to the other sequence. This contradicts dp-minimality, for instance by [DGL, Fact 2.7] with tuple blocks as in [H, Section 2]. The move to the interiors matters here; we did not apply endless triviality to lists ending or beginning at the marked term. $\square$

## 3. Finite tables and contexts

By [H, Section 4] every nonempty finite induced substructure of $M$ has a rooted plane binary tree representation with a fixed finite palette $K_p$ for tuples of each length $0\le p\le r$, with $K_0$ a singleton. Leaves are elements. Initially colours at a subtree represent exact types of tuples inside it over its exterior. We shall only require **correct decoding**, not minimality of the palette or realization of all formal colours after a change of tree.

At a leaf store the colour of its constant tuple for each length. At a binary node, if the argument positions of a tuple are split between its two children, a table depending on length and the split gives the parent colour from the two child subtuple colours, using inherited argument order. If all entries come from a single child use the map on that edge. Allow unary nodes with the same kind of edge maps. Each edge therefore carries an element of the fixed finite monoid
$$
 \mathcal M=\prod_{p=0}^r K_p^{K_p}
$$
with $fg(z)=f(g(z))$ componentwise. The root reads atomic diagrams from final tuple colours. Unused table arguments have arbitrary fixed entries. The input labels in $Q$ are carried separately at the leaves.

A **context** from ancestor $b$ to strict descendant $c$ is the segment from $b$ inclusive to $c$ exclusive with its side branches and a hole at $c$. Its side leaves are those below $b$ and not below $c$. The product on the unmarked path is written $[b:c]$ in downward path order, acting on colours upwards. Here is a precise finite record for marked contexts.

For an ordered list of $d\le2r$ distinct marked side leaves, record for each $p\le r$ and each word of length $p$ in the marks and a hole symbol the following map. If there are $a$ occurrences of the hole symbol, input a colour in $K_a$ for the ordered tuple from the hole. Output in $K_p$ the colour at $b$ for the indicated tuple of marks interspersed with those hole entries, using the stored tables. Marks may repeat or be unused. This is a formal map even for hypothetical inputs. For the word consisting entirely of holes it is the corresponding component of $[b:c]$. The **summary** of the context consists of the unmarked product and, for every $d\le2r$, the set of all such records realized by ordered lists of $d$ distinct side leaves. There are only finitely many possible summaries.

These records compose. In the upper context replace every position not bearing an upper mark by a hole. Use the lower record on those positions in order, then feed its output to the upper one. In particular every string of consecutive unmarked contexts with product $e$ acts just by $e$, on whatever tuple of lower positions occurs. We write products of marked records in this substitution sense; they act on the tuple in its original argument order, not in tree order.

## 4. The splitting lemma

Fix $s$ from Lemma 1, put $q=(2r+1)(2s+1)$ and $n=2q+3$. Consider a downward path with cuts $b_0,\ldots,b_n$ in order such that **all** contexts $[b_i,b_j)$ for $i<j$ have one and the same summary, with unmarked product $e$. Thus $e^2=e$. Write $I_i=[b_{i-1},b_i)$ for the individual blocks, $1\le i\le n$. We identify a block's side leaves with their original elements. The middle context is
$$
 D=I_{q+1} I_{q+2} I_{q+3}.
$$

Consider replacing $D$ by two serial copies with a transfer $e$ between them, retaining the original subtree at the bottom. All of the old exterior is unchanged. Each side leaf of $D$ is to survive once, either in the upper or the lower copy. Until an assignment is complete, evaluate only tuples using assigned leaves and arbitrary exterior leaves, with a leaf taken at its designated copy. Call a partial assignment **good** if every such atomic relation value is preserved. Equality is automatic since each used leaf has exactly one image. The exterior here includes the original bottom subtree and **all** leaves outside $D$.

**Lemma 2.** There is a good full assignment putting all side leaves of the first block of $D$ above and all side leaves of the last block below.

**Proof.** Assign these two blocks as stated. With only these side leaves in use every intervening unmarked run between the two blocks has product $e$ before and after duplication, since it includes the middle block originally and all changed products are powers of $e$. More explicitly, writing $U,V$ for the marked actions of the first and third blocks on the tuple, the old expression is $UeV$ and the new one is $(Uee)e(eeV)$. So this partial assignment is good.

We show that every good partial assignment can place any remaining singleton $x$. Suppose both choices fail. Take one offending atom per choice; each must involve $x$. Mark the union of their argument leaves, **at most $2r$ in all**, including all their exterior arguments.

On each side of $D$ the $q$ available blocks include a run of $2s+1$ successive blocks with no marks: divide into $2r+1$ disjoint runs first. Choose one such run on each side. Write
$$
 E=P_-\, D\, P_+
$$
for the entire interval of blocks strictly between the two chosen runs, allowing the flanking contexts $P_-,P_+$ to be empty. Put the marks outside $E$ in a parameter tuple $P$. Denote by $A_0$ the ordered list of marked leaves of $P_-$ and the marked leaves of $D$ previously assigned above, and by $B_0$ the analogous list of previously assigned lower marks in $D$ and marks of $P_+$. All marks in $E$ are accounted for by $A_0,x,B_0$.

In each empty run use its second, fourth, through $2s$-th blocks as reference intervals. Each reference interval is separated from the next, from $E$, and from the outer marks by at least one unmarked block. Because all interval summaries agree, each reference interval contains a copy of the entire marked record of $E$, with marks $A_0,x,B_0$. In the earlier intervals retain for comparison just the parts corresponding to $A_0$, giving tuples $A_{-s},\ldots,A_{-1}$ in order, and in the later intervals just those corresponding to $B_0$, giving $B_1,\ldots,B_s$. These are selections of actual leaves of the **original** tree. We do not assume any extension or homogeneity of arbitrary formal colours.

We verify two claims about these lists. In the identities below put $h_-$ and $h_+$ for the actions of the flanks on the argument positions bearing their marks, and $h_D(U)$ for the action of $D$ when the positions from its side leaves are those specified by $U$. A flank with no marks acts by $e$ if nonempty or by the identity if empty. A mark outside the particular atom being tested is simply unused.

**Claim 1.** The two lists are mutually indiscernible over $P$.

Take any atomic test on the lists and $P$. The portions of the tree outside the two runs and the intervening interval are fixed. For terms in distinct intervals, the marked actions within each interval are determined by whether it supplies an $A$ or a $B$, and which tuple positions are used. The intervening unmarked products and the unmarked margins at either end are all $e$. Consequently these tests depend only on the order of the selected terms and the specified tuple slots, except possibly when **both** $A_0,B_0$ contribute in the same interval $E$. In that exception apply goodness to the atom in question: all other used leaves, including the representatives in the reference intervals, are outside $D$. Thus its actual value equals its value in the doubled tree. The latter uses at $E$ the action
$$
 h_-\, h_D(U)\, e\, h_D(V)\, h_+, \tag{2}
$$
where $U,V$ indicate respectively the upper and lower argument positions inside $D$. This is exactly the separated-interval computation: a record using only the $A$ terms has action $h_- h_D(U) h_+^\emptyset$, and one using only the $B$ terms has action $h_-^\emptyset h_D(V) h_+$. Between them is $e$, and $h_+^\emptyset e h_-^\emptyset=e$ by idempotence. Thus for the purpose of this atom $A_0,B_0$ also behave like two successive terms in distinct intervals. If only one of the two contributes, its original marked action already agrees with the corresponding reference record. If neither contributes, $E$ is unmarked with product $e$.

This proves all required atomic invariances: the combined order is the $A$-list followed by the $B$-list, and any increasing sublist in either may be moved while the other is fixed. Equality data are preserved by disjointness of the selected marks. Quantifier elimination proves the claim.

**Claim 2.** With $x$ kept at its original position, the two offending atoms give exactly the changes prohibited in Lemma 1.

For the failed upper placement put $x$ among $U$ in (2). In the original tree leave $A_0,x,P$ fixed but replace $B_0$ by $B_1$ in that atom. The now separated computation is exactly (2) including $x$ in the upper action, by the same record multiplication. All exterior arguments in this atom not in $A_0,B_0$ are in $P$, beyond the unmarked runs. Hence moving $B_0$ to $B_1$ changes its truth value by the failure of that placement. For the failed lower placement put $x$ among $V$ in (2); moving $A_0$ to $A_{-1}$ with $x,B_0,P$ fixed yields the failed doubled value, so that atom too changes. In particular neither of the marked lists can be empty.

By Claim 1 these changes cannot be explained by the other fixed parameters without $x$. Lemma 1 rules them out, proving extendibility. Place the remaining leaves one at a time. $\square$

## 5. Applying the split inside the guarded tree construction

We give the adaptation to [G, Proposition 5] explicitly. The less obvious point is repeated use: the table summaries in Lemma 2 are taken in the **current** representation, not just in the original width decomposition. The represented structure never changes, so Lemma 1 is always available.

Use a forward Ramseyan split of the tree for the finite edge monoid $\mathcal M$, as in [G, Section 5.1], from the forward split theorem [C, DL]. It assigns levels $1,\ldots,N$, with $N$ depending only on the monoid. Along a branch, group successive occurrences of level $k$ with no smaller level between them into maximal neighbourhoods. Within each such neighbourhood any two nonempty interval products $f,g$ between occurrences satisfy
$$
 fg=f. \tag{3}
$$
In particular each is idempotent and a product between occurrences equals its first hop, a hop being the product between consecutive occurrences.

Initially every edge is rigid. A new **elastic** edge $v\to w$ of level $k$ has a preceding rigid guard $u\to v$; $u,v$ are unary, the three nodes have level $k$, and both maps are the same idempotent $e$. Protect the three nodes, keeping these triples disjoint. Rigid components are formed by deleting elastic edges.

After pruning unused leaves and their empty branches, a binary node retaining one child becomes unary with its old surviving edge map. In each maximal run of unprotected unary nodes other than the root keep just one node of minimum true level, suppressing the others and composing edge maps. If one of a binary node's children is thereby replaced by a descendant, precompose each affected mixed-table argument by the suppressed transfer on the appropriate subtuple length. These rules preserve the colour computation on every remaining tuple. A protected triple survives whole or disappears with the entire subtree below it. Suppression preserves (3), as no smaller intervening level can be lost between retained equal-level nodes without retaining a smaller minimum, and products between retained nodes remain unchanged.

At stage $k=1,\ldots,N$ work inside rigid components. We describe the surgery whenever a downward segment with no level below $k$ has at least $T$ occurrences of level $k$, for a fixed sufficiently large $T$. Discard protected nodes on its path. These can only be the initial head of an incoming elastic edge and at most two nodes of an outgoing guard at the end, because the guard nodes are unary. In the remaining list of hops strike out the first occurrence of each value. With $m=|\mathcal M|$, at most $m$ hops are lost, so an arbitrarily long consecutive unstruck run is guaranteed by increasing $T$. Each hop value there occurs already **before the run** in the same neighbourhood.

In that run choose many starts of hops of a single value $e$, spaced by at least three edges, and apply finite Ramsey on their pairs coloured by the context summaries of Section 3. Retain $n+1$ cuts with all interval summaries equal, as in Lemma 2. This uses just a fixed threshold: if $R_0$ is the Ramsey bound for $n+1$ cuts and the finite summary alphabet, an unstruck run of length $3m(R_0+1)$ suffices by pigeonhole and spacing. For example take
$$
 T=10+m+(m+1)(3m(R_0+1)+1).
$$
Every chosen interval has nonempty side leaves: its unprotected spine is at least three edges long, and after suppression there are no two successive unprotected nonroot unary nodes. The unmarked product on each interval is $e$ by (3).

Apply Lemma 2 to the chosen cuts. Duplicate only the middle three-block context $D$ as there, retaining its first-block leaves above, its last-block leaves below and each other leaf in the designated copy. More precisely, at the bottom hole of the upper copy insert a unary node $u$ at the former bottom level $k$ with the original incoming map, followed by a unary $v$ and then the root $w$ of the lower copy. Give all three nodes level $k$ and the two new edges map $e$. Make $v\to w$ elastic and protect the triple. At the bottom of the lower copy keep the original bottom subtree. This realizes the intervening transfer $ee=e$. Prune and suppress as above. The full assignment is good for **all** atoms simultaneously, so the original structure and all its leaf labels survive exactly once. No exact-colour interpretation of the modified tables is required in a later application of Lemma 2.

For clarity we record the invariant and termination checks from [G, Sections 5.2–5.3] in this setting.

* On a branch leaving in the upper copy no new neighbourhood products occur. Otherwise compare with the old branch using the exit in the lower copy or passing to the original bottom. At levels greater than $k$ the new level-$k$ nodes are barriers, leaving only old pieces. At level $k$, the entire inserted hop list down to $w$ uses values already in the common prefix of that neighbourhood before the surgery. This includes the two added $e$'s. Hence (3) holds for its enlarged hop list and therefore for products. At a lower level an interval spanning the insertion has a preceding level-$k$ hop $f$ on its initial portion just before the insertion, and the insertion's extra product $e$ is absorbed by $fe=f$. There are no new nodes of lower level on the spine.
* Associate to each rigid component the lexicographic pair consisting of the number of leaves below its root in the whole tree and the number of binary nodes in the component. The multiset of pairs decreases in the well-founded multiset order. The operated component's upper part has the same leaf count and loses a binary branching to the nonempty last block, with no new binary node. Its lower part loses at least the first block from its leaf set. A downstream component surviving twice has its leaves split into two nonempty proper subsets. A component surviving once cannot increase its pair; ancestor components are unchanged. No suppression joins components. Thus each stage terminates.
* At the end of stage $k$, a path crossing no elastic edge of level at most $k$ lies in one rigid component. It contains at most $B_k$ nodes of true level at most $k$, where $B_0=0$ and $B_k=B_{k-1}+(B_{k-1}+1)T$. Indeed split at its nodes of smaller level and apply the stopping condition. These bounds persist through later stages: a later inserted spine has no level at most $k$ and no such elastic barrier, and on a surviving branch all earlier barriers and the low levels, up to suppression, project to the old branch using the corresponding exit. In particular rigid components have bounded height.

## 6. Reading an embedding

Apply the finite-priority gap principle proved in [G, Section 5.4]. We spell out what it supplies and how it checks higher-arity relations. A rooted plane tree carries finite integer priorities and labels from a wqo. An embedding preserves ancestry, least common ancestors, plane order, priorities exactly, and increases labels. Every node strictly inside a stretched edge must have priority at least the source child's priority; skipped nodes above the root image meet the analogous root threshold. The principle gives a comparable pair in every infinite sequence.

Use the decorations of [G]: store true levels, arities, protected roles, incoming maps or a root flag, all mixed tables, root decoding and initial leaf colours under equality as applicable, and the $Q$-labels at the leaves. Also store for each $h$ the count of nodes of true level at most $h$ since the last elastic edge of level at most $h$ on the branch, including its lower endpoint, or since the root if none. These are bounded by $B_h$. Give a head $w$ of an elastic edge of level $k$ priority $k$ and every other node at depth $i$ in its rigid component priority $N+1+i$ (component roots have depth zero). All priorities are bounded, and the labels form a wqo.

Under the resulting gap embedding a rigid edge must map to an actual edge: no elastic head can be skipped, and rigid depths, including depth zero at a head, force adjacency. For an elastic edge $v\to w$ of level $k$ no head of smaller level intervenes. If $k>1$, the stored counts at $k-1$ agree at its ends and therefore at their images, without intervening reset, so there is no hidden node of true level below $k$. This last assertion is automatic for $k=1$. Thus the images of the guard triple lie in one $k$-neighbourhood. The matched guard has map $e$ and (3) gives transfer $e$ along the full image of the guarded pair, as in the source.

Now evaluate any tuple of at most $r$ source leaves, with repetitions allowed. In its connecting tree up to the root, a node with active entries in both children uses its mixed table, on precisely the same argument-position split at the matched least common ancestor, by plane order and least common ancestor preservation. Its outgoing edges are rigid. Paths with only one active child at each step act by products of the corresponding edge maps on the **current tuple length**. From the root or a child of an active branching down to the next active branching or leaf, such a path consists of rigid edges and whole guarded pairs: it cannot start in the middle of a guard whose parent is unary, or end there. Every such product is preserved in the target, including across extra nodes that use just one active child. Constant subtuples at leaves have equal initial colours. Induction through the active branchings therefore gives exactly the same root colour, and hence the same atomic diagram on the tuple. This checks all relations in both directions and all labels increase as required. The empty structure is harmless, completing the proof. $\square$

## References

* [H] [A growth gap for finitely homogenizable structures](GROWTH.md), companion research draft, Sections 2–4.
* [G] [Two distinguished vertices suffice for labelled well-quasi-ordering of hereditary graph classes](../pouzet-two-named-vertices/PROOF.md), companion research draft, Proposition 5, Sections 5.1–5.4.
* [M] D. Macpherson, [A survey of homogeneous structures](https://www.sciencedirect.com/science/article/pii/S0012365X11000422/pdf#page=6), Discrete Mathematics 311 (2011), 1599–1634, Question 2.2.7(3).
* [BL] S. Braunfeld and M. C. Laskowski, [Characterizations of monadic NIP, corrected text](https://www.math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf), Trans. Amer. Math. Soc. Ser. B 8 (2021), 948–970; [corrigendum](https://doi.org/10.1090/btran/209). See especially Conjecture 1, Theorem 1.1(6) and Appendix A.1.
* [DGL] A. Dolich, J. Goodrick and D. Lippel, [Dp-minimality: basic facts and examples](https://arxiv.org/pdf/0910.3189#page=3), Notre Dame J. Formal Logic 52 (2011), 267–288, Fact 2.7.
* [C] T. Colcombet, [A Combinatorial Theorem for Trees](https://doi.org/10.1007/978-3-540-73420-8_77), ICALP 2007, 901–912.
* [DL] M. Dumas and A. Lopez, [Well-Quasi-Ordered Classes of Bounded Clique-Width](https://arxiv.org/abs/2601.18571v3), Section 3.2.
