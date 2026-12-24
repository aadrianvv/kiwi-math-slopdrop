# The primitive actions at the binary-tree endpoint

Research draft. Proposed proof conditional on the rate-two and primitive gap arguments [P](PROOF.md) and [Gap](GAP.md). The nonprimitive spectrum and finite-cover arguments are not needed.

## 1. Statement

With the notation of Gap let $b_n$ be the number of unlabelled full rooted non-plane binary trees on $n$ leaves, and put
$$
 \beta=\lim b_n^{1/n}=2.483\ldots,\qquad q=1/\beta.
$$
For an oligomorphic group $G$ on a countably infinite set let $f_G(n)$ count the orbits on unordered $n$-sets.

**Theorem.** For a closed primitive oligomorphic group,
$$
 \liminf_{n\to\infty} f_G(n)^{1/n}\le\beta
$$
if and only if it is one of the following up to permutation isomorphism.

* A highly homogeneous group.
* $\operatorname{Aut}(S(2))$ or $\operatorname{Aut}^{\pm}(S(2))$.
* The automorphism group of the homogeneous binary branching $C$-relation, or of its unrooted $D$-relation.

The last two, and only those, give equality. Here the root limit exists and equals $\beta$. Equivalently any other primitive group outside the list has a uniform exponential lower bound of base **strictly greater** than $\beta$, with the improvement allowed to depend on the group.

The examples are classical, including the tree examples in [Simon's discussion, p. 1](https://arxiv.org/pdf/1810.06531#page=1). For the structural precedents see [Bodirsky–Jonsson–Pham, Theorems 20 and 28](https://arxiv.org/pdf/1408.2554#page=13). The first, attributed to Adeleke–Neumann, gives preservation of a $C$- or $D$-relation in the non-highly-transitive primitive case with a 2-transitive proper Jordan set. The second already classifies the closed overgroups of the **global** homogeneous binary branching $C$-action. Here we start instead from growth and derive a local homogeneous binary branching action. We include a direct local-to-global proof to account for possible changes of root and the difference between local and global tuple orbits.

On distinct leaves of a rooted finite binary tree, $C(z\mid x,y)$ says $x,y$ are the distinguished pair on the triple: their common ancestor is strictly below the three-way common ancestor. On four distinct leaves of an unrooted binary tree the $D$-relation reads the quartet split, the pairing whose two connecting paths are disjoint. We need only these distinct-entry relations. Restriction always suppresses unary vertices in rooted trees and degree-two vertices in unrooted trees. For unrooting a full rooted tree with at least two leaves, remove the degree-two root and join its two incident edges. Rooting on any edge reverses this operation. The countable homogeneous models have as ages all the corresponding finite trees in these languages. See Gap §1 for the rooted construction and [Bodirsky–Jonsson–Pham, §3](https://arxiv.org/pdf/1408.2554#page=10) for the unrooted relation. The leaf actions are primitive by two-transitivity. Their $n$-set orbit counts are the numbers of the respective unlabelled shapes, and the unrooted number lies between $b_n/(2n-3)$ and $b_n$ for $n\ge2$, by counting possible root edges. This proves the endpoint assertions for the examples. The other actions have growth at most $2^n$ by high homogeneity or the two-colour word description in P §9.

## 2. The strengthened Jordan-set step

Call an action **near** if its lower root limit is at most $\beta$. This property passes to finite parameter stabilizers, finite-index subgroups, induced actions on invariant subsets and quotients and their closures by the bounds in Gap §2. In particular the shift in the bound for marking a fixed tuple is harmless: choose the subsequence with the small upper estimate and shift the index **down** by the tuple length. We again write $G[E]$ for the permutations of $E$ belonging to $G$ when extended identically elsewhere. A $k$-region is an infinite subset on which this supported group is transitive on unordered $k$-sets.

**Lemma.** Let $G$ be closed, primitive, near, and not highly homogeneous. Suppose some 2-region is definable over finite parameters and has infinitely many pairwise disjoint translates. Then $G$ is one of the two binary-tree groups.

**Proof.** Use the proof of Gap Lemma 1 (§3), stopping before its final tree count. Everything up to that point is independent of the strict growth gap. In particular there are no nonidentity finitary permutations, so two intersecting 1-regions meet infinitely. We obtain:

1. A coinfinite parameter-definable 2-region $U$.
2. A laminar family $\mathcal L$ of proper subsets of $U$, a single orbit under its setwise stabilizer, whose members are $k$-regions for some $k\ge2$. Every pair of points of $U$ is contained in a member. There are two disjoint members, and each member contains two disjoint members.

Recall that in Gap the existence of a proper nested translate gives a proper maximizer of the region degree inside $U$; the orbit of that maximizer is laminar, since a genuine overlap would raise the degree. The chain case there is impossible independently of the growth assumption. Since two disjoint members exist and $G[U]$ is pair homogeneous, **every** two distinct points lie in disjoint members, one in each. Thus we can separate a point from any finite list of other points by taking a smallest among the finitely many separating members containing it.

For a nonempty finite set $A\subset U$, take all nonempty traces of $\mathcal L$ on $A$. These form a finite hierarchy, containing $A$ and all singletons: containment of a finite set in one member follows from pair coverage and laminarity by enlarging a member to include the next point when necessary. The maximal proper subclusters of any nonsingleton cluster partition it into at least two parts. These traces are invariant as a family under the setwise stabilizer of $U$.

Let $a_n$ be the orbit counts on $n$-sets in $U$ of this stabilizer, and $F(z)=\sum_{n\ge1} a_n z^n$. These are finite counts, and this action is near because $U$ is parameter-definable. We have the coefficientwise inequality
$$
 F(z)\ \ge\ z+\frac{F(z)^2+F(z^2)}2.
 \tag{1}
$$
Indeed any two nonempty types can be put in disjoint members of $\mathcal L$, since any finite set fits in one member and the family is a single orbit. Their two sets are the two top proper clusters of the union: they are traces, and every trace meeting both contains both. Thus the orbit of the union determines the unordered pair of types, allowing repeats.

In particular $a_{n+m}\ge a_n a_m/2$, so the $n$th roots have a limit by superadditivity of $\log(a_n/2)$, and the limit is at most $\beta$. Also $a_n\ge b_n$ by induction. In fact (1) is an **equality at every coefficient**. Otherwise if there is excess at degree $r$, then for $0<z<q$,
$$
 (F(z)-1)^2\ \le\ 1-2z-B(z^2)-2z^r,
 \qquad B(z)=\sum_{n\ge1} b_n z^n .
$$
This is impossible near $q$, since $1-2q-B(q^2)=0$ by Gap §1.

Consequently $a_n=b_n$. All binary trees occur as hierarchies by recursive choices of disjoint members. Every hierarchy must therefore be binary, and there is exactly one orbit per unlabelled shape. We write $C$ for the ternary relation of these rooted hierarchies on $U$; the finite hierarchies are compatible by restriction since they were defined by traces.

## 3. Recovering the full supported rooted action

First **every labelled matching of finite rooted tree shapes** in $U$ is realized by the setwise stabilizer of $U$. Take a tuple of $m$ distinct points and its intended image. For each tuple separately choose pairwise disjoint members of $\mathcal L$ containing the individual entries. For instance choose one around each entry excluding all others; laminarity then gives disjointness. Inflate entry $i$ to a set of size $m+i$, including the entry, in its member. Choose identical shapes at source and target for that index, with the two daughters of the inserted root having sizes at most $m$. Any such shape is available, by recursive disjoint members and the supported transitivity inside the member to include the prescribed point. For $m=1$ transitivity alone suffices.

The enlarged sets have the same unlabelled shape: the original tree has had the indicated trees substituted for its leaves. Each inserted set is recognized uniquely by size among the clusters. Proper subclusters have size at most $m$ and clusters meeting more than one inserted set have size greater than $2m$. Thus a set matching matches the payloads in the prescribed order. Correct the image of each original point independently inside the corresponding target member by its supported transitivity. This proves the assertion. Here labelled shape is equivalent to preserving all distinguished pairs, since the smallest cluster containing $x,y$ consists of these points and those $z$ for which $C(z\mid x,y)$ fails.

Next the matching can be realized **supported in $U$**. Let $A,A'$ be its source and target, contained together in a member $W\in\mathcal L$. Choose a disjoint member $W'$; this is possible for each $W$ by transport of a disjoint pair. There is $h\in G[U]$ with $hA\subset W'$. For $|A|\ge2$, take two elements of $A$ in different top children and send them into $W'$ by pair homogeneity. Every member containing these two new points then contains all of $hA$ by the spanning choice. Singletons are immediate. Now choose $k$ in the setwise stabilizer of $U$ realizing the desired matching and fixing $hA$ pointwise. This is a labelled shape matching by disjointness of $W,W'$. The commutator
$$
 k h^{-1} k^{-1} h
$$
is supported in $U$ and agrees with $k$ on $A$. Thus $G[U]$ is exactly the full automorphism group of the homogeneous rooted $C$-structure on $U$, by closedness.

Here are two local consequences.

* Each member $W$ of $\mathcal L$ is a cluster in the sense that every finite trace is a cluster. A permutation of a cluster preserving its internal $C$-relation, extended by identity, preserves $C$ on all of $U$: cross triples are unaffected as seen in the finite traces. For distinct $x,y$ in $W$ the hull of $x,y$, defined by the pair formula above, is itself such a cluster contained in $W$ (test on finite sets containing $x,y$). A global rooted automorphism swapping $x,y$ preserves this hull and hence may be restricted to it and extended by identity. More generally any finite matching inside $W$ can be realized with support there **if a pair spanning its source is matched to a pair spanning the same hull**. Indeed the extending rooted automorphism then preserves this hull. In particular we may interchange the distinguished pair of a triple in $W$ fixing its remaining point, by restricting to the hull of the distinguished pair. These observations, together with transitivity on pairs supplied by the $k$-region property, give two-transitivity supported on $W$.
* If $g\in G$ and $gW\subseteq U$ for $W\in\mathcal L$, then $gW$ is a cluster in $U$ and $g$ preserves the rooted relation on $W$. For any two points of $gW$, a supported element interchanges them, fixing all exterior points. On a triple with one exterior point, uniqueness of the distinguished pair makes the two inside points that pair. This is the cluster criterion, by the hull description. For three points within $W$, the supported interchange of the distinguished pair similarly forces their two images to be the distinguished pair in $U$ (conjugate the interchange by $g$).

## 4. Compressing and inflating

For a translate $V$ of $U$ and $x\in U\cap V$, there is a member $W\in\mathcal L$ with
$$
 x\in W\subseteq U\cap V .
 \tag{2}
$$
To see this take a finite real tuple defining $V$. Choose a member $W$ around $x$ excluding all entries other than $x$ (entries outside $U$ are already excluded). The supported rooted group on $U$ fixing the defining tuple and $x$ is transitive on $W\setminus\{x\}$: for any two such points the replacement of one by the other preserves the finite rooted pattern over those parameters, since $W$ is a cluster. Thus $W\setminus\{x\}$ is entirely inside or entirely outside $V$. The latter gives a singleton intersection of the two 1-regions $W,V$, impossible. This proves (2), also at points belonging to the defining tuple.

Every finite subset of the entire domain can be sent into $U$ by $G$. In fact the translates of $U$ cover by transitivity, and their incidence components form an invariant equivalence, hence give one component by primitivity. Use finitely many translates forming a connected cover of the given points and including $U$, and take a spanning tree on the translates rooted at $U$. At a leaf $V$ of this finite tree, move all the current points of $V$ inside its intersection with the parent, without touching the points off $V$. This is possible by (2) in the translated chart and the availability of every finite rooted shape inside any member of the translated family, using §3. Remove the leaf and continue.

For a fixed finite label set define two rooted binary trees on it to be equivalent when realizations in $U$ by tuples carrying those labels are matched by a member of $G$, not necessarily preserving $U$. This is well defined by §3, is invariant under simultaneous relabelling and is an equivalence relation. By compression it describes all global orbits of injective tuples.

Equivalence is preserved by **substitution of an arbitrary rooted binary tree at each leaf**, the same substitution for the same label on the two sides. Indeed let $g$ realize an equivalence, taking the indicated points inside $U$ to points inside $U$. By (2) for $V=g^{-1}U$ take disjoint $W_i\in\mathcal L$ around the individual points inside this intersection, shrinking by laminarity and separation if necessary. Then all $W_i$ and all $gW_i$ are clusters within their respective copies of $U$ by §3, and the maps on them preserve the rooted triples. In each $W_i$ realize the desired tree including its marked point as some leaf (first realize it and then use supported transitivity). For one-leaf substitutions just use that point. The resulting global matching via $g$ realizes the proposed substitutions. The cluster condition and inclusion of the marked points ensure the contracted trees on the positions are exactly the original two shapes. In particular the argument does not assume that arbitrary global motions preserve $U$, nor that the orbit language restricted to $U$ automatically has quantifier elimination.

## 5. Root slides and quartet interchanges

If no equivalence changes the distinguished pair of a triple, the rooted relation extends to the whole domain: test it after sending the triple into $U$. This is independent of the motion used. For any finite set, sending all its points to $U$ shows that the extended rooted pattern is consistent, and determines the tuple orbit exactly by §3. The global structure is therefore homogeneous with the full rooted age. Its group is $G$ by closedness.

Otherwise all three labelled rooted triple shapes are equivalent, by relabelling. The substitution property then allows a root to slide between any two incident edges of the same unrooted binary tree. Indeed at their common internal vertex the three incident branches are rooted trees, and the change of root edge changes which branch stands alone in the top split. It follows that all ways of rooting a fixed unrooted labelled tree give equivalent shapes.

Now suppose no equivalence changes the unrooted split of a quartet. As in the rooted case test the quartet after moving it into $U$. Quartet splits determine the whole unrooted labelled tree: choose one leaf and root the remaining tree at its attachment, reading all rooted triples from quartets with the chosen leaf. Trees on at most three leaves are unambiguous. Since all root placements are equivalent, the quartet pattern determines exactly the global tuple orbit. Thus the corresponding homogeneous unrooted structure has group $G$.

Finally, if some equivalence changes the quartet split, then by root slides and relabelling all three unrooted labelled quartet shapes are equivalent in any rooting. By substitution this permits every nearest-neighbour interchange at any internal edge: root on that edge, taking the four branches as the substitutions in the two rooted quartets. All unrooted binary labelled trees of each given size are connected by these changes. Indeed to make two designated leaves siblings, if necessary take the first internal edge along their path and pair the first leaf with the branch containing the other leaf, decreasing their distance by one. Once they are siblings, contract the pair to one leaf, use induction, and carry out the reduced moves with the pair substituted back. This proves that all injective tuples of a given length are conjugate, contrary to non-high homogeneity. This completes the proof of the lemma. $\square$

## 6. Passing through the chart dichotomy

For completeness we verify exactly how to use the strengthened lemma at the endpoint. Let $G$ be as in the theorem and near, not highly homogeneous. If it has a 2-region of the kind in the lemma, we are done. Otherwise we may still use the **exclusion** of Gap Lemma 1 for $G$ itself, by this case assumption.

The finite-chart rule in Gap §2 holds unchanged with near in place of small: its growth contradictions are factorial or of base three. The numerical composition rule (2) of Gap holds too, since failure gives a uniform base strictly greater than $\beta$. Thus it suffices to exclude an ordinary chart with infinite fibres. Gap Lemmas 2 and 3 still apply, including in their stated generalized chart setting, since all their growth contradictions use that composition rule and the only Jordan-set input is now our case assumption. In particular the two candidate fibre actions are the matching case and the two-class case, indistinguishable from their minimal patterns through size six.

* **Matching.** As in Gap §5 the finite-exterior matching-block projections $K_C$ are primitive and homogeneous on subsets through size six. They are near by the parameter and quotient bounds. If such a projection is not highly homogeneous, it has an infinite-fibre chart by the finite-chart rule (its triple homogeneity excludes the local orders). Pulling that chart back as in Gap §5 gives a 2-region in $K_C$ which is definable with finite parameters and has infinitely many pairwise disjoint translates. To recall the point, the new fibre is a union of matched pairs; the supported action on the fibre preserves the matching and has just two pair orbits by the generalized lemmas **in $G$**. All cross pairs are therefore conjugate, giving supported pair homogeneity on the corresponding set of blocks. Its definability and disjoint translates hold in the block action by the block chart. Apply our strengthened lemma to $K_C$. The rooted group distinguishes two shapes on four leaves, and the unrooted group distinguishes two on six leaves: the four internal vertices may form a path or a star. Both contradict homogeneity through six. Thus the projections are highly homogeneous, and the rest of Gap §5 applies verbatim. In particular the flip kernel is proper here because a single flip is a nonidentity finitary permutation in the original primitive group.
* **Two classes.** Gap Lemma 4 applies unchanged: its eventual pair region in one class would contradict the case assumption for $G$ itself. Hence the finite-exterior projections with one or two opposite points fixed setwise in Gap §6 must still be highly homogeneous. Indeed they are primitive, near and homogeneous on four-sets. Otherwise the finite-chart rule would again give an infinite-fibre chart, which lifts into that one class exactly as in Gap §6, contrary to Lemma 4. Here one should **not** try to exclude the unrooted group by four-set homogeneity. The rest of Gap §6 uses only these projections, stabilization, the whole-profile bound and endless indiscernible triviality. It gives the same contradiction to the case assumption on $G$.

Thus no infinite-fibre chart is possible in the remaining case. The finite-chart rule gives one of the local-order actions. This proves the theorem. $\square$
