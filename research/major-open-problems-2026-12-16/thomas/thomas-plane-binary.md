# Eleven first-order reducts of the generic plane binary leaf structure

Let $P=(X;C,<)$ be the homogeneous countable binary leaf structure with its generic **convex** linear order, the limit of finite rooted binary leaf trees with their left-to-right order. Write $C(x;y,z)$ for "$x$ is outgroup to $y,z$", including $C(x;y,y)$ for $x\ne y$. Write $Q(ab;cd)$ for the usual unrooted quartet ($ab$ and $cd$ have disjoint joining paths); we need it only on distinct entries. Let $B$ be ordinary linear betweenness, $O$ the cyclic order from $<$, and $S$ the separation relation of $O$ (crossing pairs). Write $G=\operatorname{Aut}(P)$ and omit $X$ from automorphism-group notation.

**Theorem.** The closed permutation groups on $X$ containing $G$ are precisely the following eleven:
\[
\begin{array}{ll}
 \operatorname{Aut}(<),\ \operatorname{Aut}(B),\
 \operatorname{Aut}(O),\ \operatorname{Aut}(S),\ \operatorname{Sym}(X);
 \\[1mm]
 G,\ \operatorname{Aut}(C,B),\ \operatorname{Aut}(C);
 \\[1mm]
 \operatorname{Aut}(Q,O),\ \operatorname{Aut}(Q,S),\ \operatorname{Aut}(Q).
\end{array}
\]
Thus there are exactly eleven parameter-free first-order reducts up to first-order interdefinability. This is the ordered leaf structure, not the unordered one or the homogeneous semilinear order.

## 1. Inputs and the reduction to quartets

We use the following results.

* [Bodirsky–Jonsson–Pham, Proposition 3 and Theorem 9 (Leeb)](https://arxiv.org/pdf/1503.07310#page=12) give the ordered limit and Ramsey theorem. [Bodirsky–Jonsson–Pham, Theorem 28](https://arxiv.org/pdf/1408.2554v2) gives the three closed overgroups of $\operatorname{Aut}(C)$ itself. We also use the classical five-reduct theorem for the countable dense linear order (Cameron, *Transitivity of permutation groups on unordered sets*).
* We use [Adeleke–Neumann, *Primitive permutation groups with primitive Jordan sets*, Theorem 5.4](https://doi.org/10.1112/jlms/53.2.209), in the form recorded by [Bradley-Williams, Theorem 1.3.4](https://etheses.whiterose.ac.uk/id/eprint/9006/1/0_DavidBW_thesis_revision_V6_PV.pdf#page=37): a primitive group with a proper primitive Jordan set, not highly homogeneous, preserves a dense semilinear order, betweenness relation, $C$-relation or $D$-relation. Highly homogeneous means transitive on unordered subsets of each finite size. We only use simple necessary axioms on distinct entries, spelled out below. The $C$- and $D$-relations in this theorem are nontrivial on distinct entries, not the pure repetition tables; compare the axioms in [Bodirsky–Jonsson–Pham, §§2–3](https://arxiv.org/pdf/1408.2554v2) and Bradley-Williams, Definitions 1.2.11, 1.2.20, 1.2.21. In particular density (C7) applied to $C(x;y,y)$ with $x\ne y$ forces a distinct triple, and density (D6) applied to $D(x,y;z,z)$ for distinct $x,y,z$ forces a distinct quartet.

Let $H$ be a closed overgroup. The action of $G$ on unordered pairs is transitive, hence $H$ is primitive. The two child sets at a rooted split are examples of proper primitive Jordan sets: each is infinite and co-infinite, and the pointwise stabilizer of its complement acts transitively on its unordered pairs. Indeed the old ordered structure inside is homogeneous with the same finite extensions as $P$, and any old automorphism there extends by identity outside. This follows by performing finite extensions inside the child while keeping defining leaves of the split; for a new root above the finite child data, graft it on the edge inside that child. All finite diagrams meeting the complement see the child as a single clade. The Jordan property passes to $H$.

If $H$ is highly homogeneous then it contains $\operatorname{Aut}(<)$. For each length choose a finite ordered binary tree containing every shape of that length, and a pair-Ramsey witness for this tree with two colours. By high homogeneity some element of $H$ maps the underlying leaves of the witness to an ordered comb of that size (every increasing triple in a comb has the same designated extreme as outgroup). Colour increasing pairs by preservation or reversal of order under this map. In the homogeneous copy all increasing tuples of the given length have images of the same old labelled type, so they are $H$-equivalent. All old increasing types occur there. Closedness now gives $\operatorname{Aut}(<)$, and Cameron gives the first line of the list.

Otherwise apply the Jordan theorem. A nontrivial strict semilinear order invariant under $G$ must agree with $<$ up to reversal by transitivity on increasing pairs. For the other possibilities use the following small finite check.

On an increasing triple, a betweenness relation chooses at most one middle element, and a $C$-relation at most one outgroup. Code no choice by $-1$, otherwise use positions $0,1,2$. There are two old shapes, left and right outgroup in that order. On an increasing quartet a $D$-relation selects at most one split; code no choice by $0$, otherwise by the position $1,2,3$ paired with the first point. In increasing order the five old quartet shapes are
\[
  0(1(23)),\quad 0((12)3),\quad (01)(23),\quad (0(12))3,\quad ((01)2)3.
\]
The nonempty tables passing the distinct-entry axioms
\[
\begin{array}{l}
 B'(a;b,c)\ \Rightarrow\ B'(a;d,c)\ \vee\ B'(a;b,d),\\
 C'(a;b,c)\ \Rightarrow\ C'(a;d,c)\ \vee\ C'(d;b,c),\\
 D'(ab;cd)\ \Rightarrow\ D'(eb;cd)\ \vee\ D'(ab;ce)
\end{array}
\]
are respectively
\[
    (1,1);\qquad (0,0),(0,2),(2,2);\qquad
    (1,1,1,1,1),(1,3,1,3,1).
\]
Here $B'(a;b,c)$ means $a$ between $b,c$. The check uses only finite enumeration; a reproducible version follows at the end.

Thus the possibilities force preservation of $<$, $B$, the old $C$, or the old $Q$. In detail, the constant extreme outgroup tables recover $<$ or its reverse by existentially choosing the other member of a triple. The constant $D'$ table means that the two pairs have disjoint convex hulls in the line. It recovers betweenness: $a$ is between $b,c$ iff there is **no** fourth point $d$ with $D'(ad;bc)$. The remaining $D'$ table is exactly $Q$.

## 2. The linear order and its normalizer

Use the order interval lemma in [the order-only plane proof, §1](../phylogeny-csp/csp-plane-order-only.md): a closed group between $G$ and $\operatorname{Aut}(<)$ is one of the endpoints. Thus if $H\le\operatorname{Aut}(B)$, either it contains the full order group or its increasing subgroup is exactly $G$. In the latter case that subgroup is normal, so $H$ normalizes $G$.

The normalizer of $G$ is $\operatorname{Aut}(C,B)$. Indeed a normalizer permutes the two ordered pair orbits, so preserves order up to reversal. A global mirror preserving $C$ and reversing $<$ exists by mirror symmetry of the age and uniqueness of its homogeneous limit. After composing with it if necessary, consider an increasing normalizer. It either fixes both increasing triple shapes or interchanges them. The latter is impossible: the five quartet shapes listed above have increasing triple shape words, in lexicographic order of the four triples, $0000,0001,1100,0111,1111$ (0 means left outgroup). The complement $0011$ of $1100$ is absent. Thus the increasing normalizer preserves $C$. The converse follows since the mirror normalizes $G$. This proves the stated interval inside $\operatorname{Aut}(B)$ and will also handle global reversal below.

It remains to consider $H\le\operatorname{Aut}(Q)$, since preservation of $C$ implies preservation of $Q$.


## 3. Nodes, root directions and signs

An old node $n$ is the least common ancestor of some $a<b$, represented by the cluster and its three directions
\[
 U_n=\{x:\neg C(x;a,b)\},\qquad
 U_n^0=\{x:C(b;a,x)\},\quad U_n^1=\{x:C(a;b,x)\},\quad
 U_n^\infty=X\setminus U_n.
\]
The first two directions partition $U_n$ in increasing order. A defining pair is just a pair in the two different children. The cluster order is inclusion, with the larger cluster called higher; nodes are nested or disjoint and have a least common ancestor. There are always higher nodes, and between any two comparable distinct nodes one can insert an intermediate one with prescribed child $0$ or $1$ leading to the lower node. These assertions and all finite incidence statements below may be checked in finite rooted trees containing defining pairs, by the extension property. In particular every direction is nonempty.

Equivalently each node is an **unrooted** median of three leaves, one in each direction. The reduced unrooted finite leaf tree, obtained by suppressing the root of degree two, is determined by its quartets. Indeed on at least four leaves a pair is a cherry iff it is paired against every disjoint pair: otherwise choose leaves off the path at the two different neighboring vertices of the pair. Delete one member of a cherry, reconstruct inductively, then restore it. The three-leaf case is unique. Consequently every $h\in\operatorname{Aut}(Q)$ acts on nodes and their directions, by mapping median triples. Equality of medians and all direction incidences are tested in a finite common unrooted tree, retaining the three witnesses for each median. Write $d_n(m)$ for the direction from $n$ to a distinct node $m$. It is $\infty$ exactly when $m$ is not a descendant of $n$.

Write $\sigma_h(n)$ for the local permutation of the three direction labels $(\infty,0,1)$ from $n$ to $h(n)$ and $\gamma_h(n)\in\mathbb F_2$ for its parity. In particular
\[
 \gamma_{fg}(n)=\gamma_g(n)+\gamma_f(g(n)).
\]
The cyclic order $O$ on a triple is exactly the cyclic order of these labels at its median. Hence preserving $O$ means every sign is zero, and reversing $O$ means every sign is one. Preserving $S$ means precisely one of those alternatives: on four points the crossing pair partition determines cyclic order up to reversal, so any two triples sharing two points have the same orientation-change sign; this connects all triples.

The outgroup of a distinct triple is the leaf in its median's exterior direction. Thus $h$ preserves $C$ iff every $\sigma_h(n)$ fixes $\infty$. More locally, if $\sigma_h(n)$ fixes $\infty$, then $h:U_n\to U_{h(n)}$ is a rooted $C$-isomorphism: test any triple in the cluster against a fourth leaf in its exterior using $Q$. It therefore preserves the exterior direction at every descendant as well. Fixing the root direction and preserving the cyclic orientation are **different** conditions.

## 4. The path of a root change

Put $P_h=\{n:\sigma_h(n)(\infty)\ne\infty\}$. If $n\in P_h$ and $p$ is strictly higher on its ancestor chain, then $h(p)$ is strictly below $h(n)$, since the exterior direction at $n$ goes to a child. Thus $p\in P_h$ and $d_p(n)=\sigma_h(p)^{-1}(\infty)$. Two incomparable nodes of $P_h$ would require two such directions at their join. Hence $P_h$ is a chain, closed upwards under ancestors, and $h$ reverses it onto $P_{h^{-1}}$. When nonempty, it has neither a first nor a last node.

For $n\in P_h$ let $\ell(n)\in\{0,1\}$ be the child other than $\sigma_h(n)^{-1}(\infty)$, called the **side child**, and put $r(n)=\sigma_h(n)(\ell(n))$. This is the side child of $h(n)$ on the inverse path. In particular
\[
 \sigma_h(n)(\infty)=1-r(n),\qquad
 \sigma_h(n)(1-\ell(n))=\infty,\qquad
 \gamma_h(n)=1+\ell(n)+r(n)\pmod 2.                      \tag{1}
\]
Both $\ell$-values occur strictly between any two path nodes, by the intermediate-node extension of §3. Both $r$-values do also, by applying it to the inverse path.

If $P_h\ne\varnothing$, every node $m$ outside the path lies within a side child at some path node. To see this take $n\in P_h$; $m$ cannot be an ancestor of $n$. For incomparable nodes take their join, and if $m$ is below $n$ in its side child there is nothing to prove. Otherwise $m$ is below $n$ in the child leading along the path. Then $h(m)$ is in the exterior of $h(n)$ and $h(n)$ is in the exterior of $h(m)$, so they are incomparable. Their join $h(p)$ is strictly between them in the unrooted tree, so $p$ lies strictly between $n$ and $m$. As $h(p)$ lies above $h(n)$ while $p$ is below $n$, $p$ changes root direction, and $m$ lies in the side child at $p$ since $h(m)$ is below $h(p)$. This proves the assertion. In particular every off-path node admits a strictly higher off-path ancestor, by inserting one inside that side child; this last fact also holds for the empty path.

## 5. Opposite signs in a rooted region give the full rooted group

Suppose some $h\in H$ has two different signs among the nodes of a cluster $U_w$ with $w\notin P_h$, counting $w$ itself. We prove
\[
                              \operatorname{Aut}(C)\ \le H.           \tag{2}
\]
We can take comparable nodes $m_1$ strictly above $m_2$ with different signs, using their join if necessary. By §4 take a strict ancestor $u$ of $m_1$ off the path. The map $h$ is a rooted isomorphism on $U_u$.

Take a leaf $a$ below $m_2$ in the same child digit there as the digit at $m_1$ leading to $m_2$. Choose $x,y$ in the opposite children at $m_1,m_2$, respectively. They are on the same side of $a$, while $h(x),h(y)$ are on opposite sides of $h(a)$, by the opposite signs.

Take any finite ordered labelled anchor diagram, with a distinguished leaf. Realize it in $U_{h(u)}$ with that leaf at $h(a)$, placing every other anchor outside $U_{h(m_1)}$. This is possible by grafting the successive ancestor side subtrees of the distinguished leaf onto the edge between $h(m_1)$ and $h(u)$ by finite extension. Pull the anchors back by $h$. Over these pulled-back anchors $x,y$ have identical old types: each forms a cherry with $a$ on the same side. An element $g\in G$ fixing these anchors pointwise sends $x$ to $y$. Thus $hgh^{-1}$ interchanges the two ordered alternatives for attaching one cherry leaf in the sense of sending one extension to the other, while fixing the target anchors pointwise. By old homogeneity, using old maps before and after, this realizes the corresponding change for **any** actual anchor diagram and actual extensions of these two types.

An extra invariant is essential. These maps are rooted isomorphisms on the minimal cluster containing the enlarged finite diagram, onto the corresponding target cluster. For two or more anchors the cluster is the minimal cluster of the anchors themselves, since the extra leaf forms a cherry. For a single anchor, $g$ takes the minimal cluster of $(a,x)$ to that of $(a,y)$; both are inside $U_u$. In both cases the claim follows since $h$ is a rooted isomorphism on $U_u$. Old maps preserve the same invariant.

Now induct on the size of a finite rooted $C$-isomorphism of labelled leaf diagrams, realizing it by an element of $H$ that is a rooted isomorphism on the entire minimal cluster, for size at least two. Pairs are covered by the preceding change and old homogeneity. At larger sizes remove one member of a rooted cherry. The minimal cluster has not changed, so the inductive map takes the omitted leaf to a cherry extension of the correct anchor in the target, possibly on the wrong side. Correct that extension by the preceding construction, or by old homogeneity if the side agrees. This preserves the cluster invariant and proves the induction. Closedness proves (2).

By Bodirsky–Jonsson–Pham, Theorem 28, in this case $H$ is $\operatorname{Aut}(C)$ or $\operatorname{Aut}(Q)$, since we are inside $\operatorname{Aut}(Q)$.

## 6. Otherwise every element has a global orientation sign

We may therefore assume for **every** $h\in H$ that at an off-path node the sign agrees with that of every descendant. If $P_h$ is empty then all signs are equal by taking common ancestors. Fix $h$ with $P_h$ nonempty. On each side child at $n\in P_h$ there is a common sign $a(n)$ for its internal nodes, since two of them have a join within that child.

First suppose $n_1,n_2\in P_h$ satisfy $r(n_1)=r(n_2)$. Choose a common strict ancestor $p$ on the path. The node $h(p)$ is below each $h(n_i)$ in its non-side child. Select an internal node $m_i$ in each source side child at $n_i$. The two nodes $h(m_i)$ lie in clades disjoint from $U_{h(p)}$ on the **same** linear side of that cluster. There is $g\in G$ fixing $h(p)$ as a node and sending $h(m_1)$ to $h(m_2)$: use a defining pair at $h(p)$ and an ordered pair at each of the other nodes, with the same ordered two-cherry diagram. For $k=h^{-1}gh$, the node $p$ is fixed with all directions fixed. Hence $\gamma_k$ vanishes at $p$ and at every descendant, so
\[
                     0=\gamma_k(m_1)=a(n_1)+a(n_2).
\]
Next choose $g\in G$ sending $h(n_1)$ to $h(n_2)$ and put $k=h^{-1}gh$ again. At $n_1$ the exterior goes to the exterior, since the two images of $\infty$ under $\sigma_h(n_i)$ agree. The side child goes to the side child. Thus the sign at $n_1$ equals the sign in that side child, which is $a(n_1)+a(n_2)=0$. It follows that $\gamma_h(n_1)=\gamma_h(n_2)$.

By (1), $\ell(n)$ is a function of $r(n)$ on the path. Both labels take both values, so this function is a bijection. Equation (1) now gives a **constant** sign on the path. This argument applies to every element of $H$ with nonempty path.

Finally fix $m$ on the path and take $n$ there with $r(n)\ne r(m)$. Take $g\in G$ mapping $h(n)$ to $h(m)$. Now $k=h^{-1}gh$ changes exterior at $n$ and has sign $\gamma_h(n)+\gamma_h(m)=0$ there. Therefore $\gamma_k$ vanishes on its entire path. For a strict ancestor $p$ of $n$ we have $p\in P_h\cap P_k$, and $gh(p)$ lies in child $1-r(n)=r(m)$ at $h(m)$. The sign of $h^{-1}$ there is $a(m)$, because $h$ maps the side child at $m$ onto that child. Thus
\[
                     0=\gamma_k(p)=\gamma_h(p)+a(m).
\]
Every side sign equals the path sign; §4 accounts for all remaining nodes. This proves $H\le\operatorname{Aut}(Q,S)$.

## 7. Rerooting, existence and distinctness

Put $H^+=H\cap\operatorname{Aut}(O)$, a normal subgroup of index at most two. The group preserving $C$ and $O$ is exactly $G$: at a node a local even permutation fixing $\infty$ fixes all directions, in particular the order of both children, which gives the order of every pair. Thus if $H^+$ preserves $C$, it equals $G$ and $H$ lies in its normalizer from §2, giving $G$ or $\operatorname{Aut}(C,B)$.

Otherwise take $h\in H^+$ changing the root direction at a node $n$. Its local permutation there is a nontrivial three-cycle; $h^{-1}$ has the other cycle at $h(n)$. We show $H^+=\operatorname{Aut}(Q,O)$.

A finite unrooted trivalent leaf diagram with at least three leaves carries the cyclic order of the directions at each internal vertex, read off from $O$ on triples. To recover the old plane rooted diagram, one specifies a root-bearing edge **and the order of the two root children** after subdividing that edge. At each remaining vertex the parent direction and cyclic order then fix the order of its children.

Consider moving the root from one edge incident to a vertex to either of the two other incident edges, preserving the unrooted oriented diagram. Realize this vertex at $n$ (or at $h(n)$ using the inverse) and choose the cycle giving the prescribed new root direction: the block in the old exterior slot is at $\infty$, and the block that must become exterior is put at $\sigma_h(n)^{-1}(\infty)$. The three blocks are given rooted plane trees with their attachment towards the vertex. Place them as follows:
* the old exterior block inside a side child of some strict ancestor $p\in P_h$ of $n$;
* the block that becomes exterior inside a side child of a strict descendant $q\in P_h$ of $n$;
* the remaining block inside the side child at $n$.

Each block can be placed inside an off-path subcluster, so its internal rooted order is preserved by $h$ (rooted isomorphism and zero signs). Initially the root split is at $p$, and after the map it is at $h(q)$. By §4 we may choose $\ell(p)$ to prescribe the old root order and, **independently**, $r(q)$ to prescribe either new root order. The same reasoning applies for the inverse cycle. Old homogeneity transports the move to any realizations of these diagrams. Iterating along the connected edge graph gives every root placement, and a move out and back changes the root order if needed. This realizes every finite $(Q,O)$-isomorphism by an element of $H^+$, using §3 for the underlying unrooted tree. For one or two entries the same conclusion for restrictions of actual automorphisms follows by including extra leaves. Closedness proves $H^+=\operatorname{Aut}(Q,O)$; allowing global reversal gives either that group or $\operatorname{Aut}(Q,S)$.

For clarity all groups on the list occur. Each displayed group is closed and contains $G$. A positive root change exists: $(X;Q,O)$ is homogeneous by one-point extension and back-and-forth. In a reduced unrooted diagram on at least three leaves a new leaf attaches at a prescribed edge with either cyclic orientation there. Graft on the corresponding old rooted edge on either side to realize the orientation. If that edge bears the old root, graft just above one of its two child blocks and below the root, again on either side; after suppressing the root this is the prescribed extension. Starting with two leaves either cyclic orientation of a triple is possible. Thus in particular a cyclic permutation of a triple extends, changing its outgroup. The preceding proof shows that adjoining such an element to $G$ and taking closed generation yields $\operatorname{Aut}(Q,O)$; adding a global mirror yields $\operatorname{Aut}(Q,S)$. The mirror alone with $G$ yields $\operatorname{Aut}(C,B)$. A mirror restricted to one child set, using an internal order-reversing rooted isomorphism there and fixing the complement, preserves $C$ but has nonconstant signs. With $G$ it generates $\operatorname{Aut}(C)$ topologically by §5, and adding the positive root change generates $\operatorname{Aut}(Q)$. The internal mirror exists by the extension property in that child. These witnesses separate the six tree groups. None is highly homogeneous: even without orientation a six-leaf diagram with three cherries cannot map to one with two. The five classical order groups are distinct and highly homogeneous. The reduct conclusion follows by the closed-group correspondence for $\omega$-categorical structures, since the old finite relational homogeneous structure is $\omega$-categorical.

## Appendix: finite check for §1

The following Python enumeration includes the empty table for each relation. The function "sub" suppresses unary vertices, with leaves relabelled in increasing order. For $D'$ we encode each tested split by the index of the sorted quartet shape and the position paired with the minimum.

```python
from functools import lru_cache
from itertools import product, permutations
@lru_cache(None)
def tr(a,b):
 if a==b:return [a]
 return [(x,y)for c in range(a,b)for x in tr(a,c)for y in tr(c+1,b)]
@lru_cache(None)
def sub(T,I):
 if type(T)==int:return I.index(T) if T in I else None
 x,y=(sub(t,I)for t in T)
 return x if y is None else y if x is None else (x,y)
def pat(T,*u):
 I=tuple(sorted(u));return tr(0,len(I)-1).index(sub(T,I))
for kind in 'BC':
 for V in product(range(-1,3),repeat=2):
  def Q(T,x,y,z):return sorted([x,y,z]).index(x)==V[pat(T,x,y,z)]
  if all(not Q(T,a,b,c) or Q(T,a,d,c) or (Q(T,a,b,d) if kind=='B' else Q(T,d,b,c)) for T in tr(0,3) for a,b,c,d in permutations(range(4))):print(kind,V)
checks=set()
for T in tr(0,4):
 for a,b,c,d,e in permutations(range(5)):
  def lab(x,y,z,w):
   u,v,r,s=[sorted([x,y,z,w]).index(k) for k in [x,y,z,w]]
   return pat(T,x,y,z,w),[v,u,s,r][[u,v,r,s].index(0)]
  checks.add((lab(a,b,c,d),lab(e,b,c,d),lab(a,b,c,e)))
print(tr(0,3))
for V in product(range(4),repeat=5):
 if all(V[i]!=v or V[j]==w or V[k]==x for (i,v),(j,w),(k,x) in checks):print("D",V)

```


The exact classification here concerns the generic **convex plane order** added to the rooted leaf relation. It is not the previous unordered (C)-relation theorem or a classification of reducts of the semilinear node hierarchy. Targeted searches located these neighboring results but not this exact list; priority remains provisional.
