# All first-order reducts of the generic plane binary leaf structure

This completes the unordered-signature step for the plane **binary** case. Inputs used here are the companion [order-only proof](csp-plane-order-only.md) (including its order-group lemma and sorted-predicate solver) and the unary reachability lemma in [valence proof](csp-phylogeny-valence.md) §2. All first-order definitions are parameter-free.

**Theorem.** Let $P=(D;C,<)$ be the countable homogeneous leaf structure of finite rooted plane binary trees with the convex leaf order. The CSP of every finite-signature relational first-order reduct $A$ of $P$ is in P or NP-complete. Neither the order nor any rooted or unrooted predicate need be named.

## 1. Nonavoidance

Write $G=\operatorname{Aut}(P)$ and $H=\operatorname{Aut}(A)$. As usual, $C(x;y,z)$ means that $x$ is the outgroup, allowing $y=z\ne x$. NP membership follows by guessing a partition of the variables and an ordered binary tree on the distinct values; every predicate of $A$ has a finite table on the old diagrams.

If a finite old pattern is avoidable (on every finite sample some endomorphism has image omitting it), use the first two paragraphs of the order-only proof §2. They do not assume order preservation by $H$. In brief, Ramsey canonization of one avoiding endomorphism on each sufficiently large finite witness gives either constants, images in one ordered comb, or injective maps with fixed order direction and a bijection of the two increasing triple shapes. The last gives injections, hence permutations, on each finite set of injective labelled types of a fixed size, contrary to avoidance. The first two cases yield a trivial or homomorphically equivalent temporal problem.

Otherwise the unary reachability lemma gives pp-definability of every $H$-orbit on tuples in $A$. This also gives the usual finite pins: for a fixed tuple $F$, every orbit of the pointwise stabilizer $H_{(F)}$ is pp with these pins, by using the orbit on the concatenated tuple. Fixed pin names can be eliminated simultaneously in a CSP by existentially choosing one common tuple in the orbit of $F$ and transporting back by an automorphism. No closure of pp under unions is being used.

The group $H$ is not highly homogeneous: otherwise each finite set could be carried to an ordered comb of the same size, avoiding the balanced four-leaf shape. It is primitive because $G$ is transitive on unordered pairs. An old child cone $V$ is a full copy of $P$ and its internal automorphisms extend by the identity off $V$. Indeed, its internal extension property follows by grafting finite patterns below that child in the defining finite diagram; all outside incidences depend on the whole cone as one block. Equivalently $V=\{z:C(b;a,z)\}$ for suitable $a,b$. Thus the pointwise stabilizer of the complement acts primitively on $V$. It is a proper Jordan set, of infinite size and with infinite complement.

## 2. Jordan alternatives and the finite checks

Use [Adeleke–Neumann, Theorem 5.4](https://doi.org/10.1112/jlms/53.2.209), in the form stated in [Bradley-Williams, Theorem 2.1.4](https://etheses.whiterose.ac.uk/id/eprint/9006/1/0_DavidBW_thesis_revision_V6_PV.pdf#page=49). For an infinite primitive group with a primitive proper Jordan set that is not highly homogeneous, there is an invariant dense semilinear order, C-relation, betweenness relation, or D-relation. These are **a priori other** relations. See also the latter reference, Definitions 1.2.11, 1.2.20 and 1.2.21 for the axioms used below.

A semilinear order forces one of the two old linear orders: its strict part is nonempty (distinct points have a common upper bound, up to duality), and there is just one orbit of increasing pairs and one of decreasing pairs. For each of the other alternatives we only need the table on distinct elements. It is nonempty. For betweenness this follows from density B5. For a dense C-relation apply C7 to C4 on $x;y,y$ with $x\ne y$: the witness differs from both arguments. For a dense D-relation start with $D'(x,y;z,z)$ for mutually distinct $x,y,z$ by D4 and use D6: the witness $v$ satisfies both $D'(v,y;z,z)$ and $D'(x,y;z,v)$, hence is different from all three. Here D1,D2 forbid intersection of opposite pairs.

The tables are $G$-invariant. On a strictly increasing triple there are two old shapes, $a(bc)$ and $(ab)c$, in that order. For each shape record index $0,1,2$ of the designated center (B) or outgroup (C), and $3$ if there is none. Symmetry and exclusion B1–B2, C1–C2 make these records unambiguous. For a D-relation take the five old increasing quartet shapes
$$a(b(cd)),\quad a((bc)d),\quad (ab)(cd),\quad (a(bc))d,\quad ((ab)c)d.$$
In each record $0$ for no split and respectively $1,2,3$ for $ab|cd,ac|bd,ad|bc$. This uses D1–D2. The following are all surviving records even if one imposes only the third axiom on distinct inputs:
$$
\begin{array}{c|l}
B&11,\ 33\\
C&00,\ 02,\ 22,\ 33\\
D&00000,\ 11111,\ 13131 .
\end{array}
$$

Here is a complete small enumeration algorithm. Generate the ordered binary trees on a sorted list recursively, with singleton as base, splitting at each internal gap and independently picking the two subtree shapes. Restriction of a tree to a sublist deletes other leaves and suppresses unary nodes. To evaluate $b(p,q,r)$ or $c(p,q,r)$ restrict to those labels, look up the shape on their increasing rearrangement, and return whether the designated position is occupied by $p$ (false for code 3). To evaluate $d(p,q,r,s)$ use the quartet lookup and test the unordered split $pq|rs$ (false for code 0).

    for b,c separately over words in {0,1,2,3}^2:
      for T in trees(0,1,2,3), (p,q,r,s) in permutations of its labels:
        for B reject if b(p,q,r) and neither b(p,q,s) nor b(p,s,r)
        for C reject if c(p,q,r) and neither c(p,s,r) nor c(s,q,r)
      keep unless rejected
    for d over words in {0,1,2,3}^5:
      for T in trees(0,1,2,3,4), (p,q,r,s,t) in permutations of its labels:
        reject if d(p,q,r,s) and neither d(t,q,r,s) nor d(p,q,r,t)
      keep unless rejected

The tree loops have sizes 5 and 14. No representation theorem for general betweenness or unresolved quartets is needed. The [standard-library Python replay](plane-jordan-exact.py) verifies the table.

Discard the all-empty records. The two constant C choices recover the increasing or decreasing order by existentially completing a designated outgroup pair to a distinct triple. The record $02$ is the old $C$. The D record $11111$ is the linear separated-pairs relation: on distinct $x,y,z$, the point $y$ lies between $x,z$ iff **no** fourth distinct $w$ gives $D'(xz|yw)$, by choosing $w$ in the same exterior ray as $y$ in the outside case. The record $13131$ is exactly the old unrooted quartet $D^\circ$ (forget the root and suppress the resulting degree-two vertex). Thus $H$ preserves old linear betweenness or $D^\circ$; preserving old $C$ also implies the latter.

## 3. The betweenness alternative

Every betweenness-preserving bijection of a linear order is increasing or decreasing: fix the orientation of one pair and compare pairs in ordered triples. Put $J=H\cap\operatorname{Aut}(<)$. The order-only lemma gives $J=\operatorname{Aut}(<)$ or $J=G$. The first case makes $A$ a temporal language, since every relation is a union of finitely many order types. In the second, $J$ is normal in $H$, so for each $h\in H$ the pullback of old $C$ by $h$ is $G$-invariant. Its table cannot be all-empty or an extreme comb (pull back a balanced quartet by $h^{-1}$). Thus it is old $C$, by §2. In particular $H$ preserves $D^\circ$ in this remaining case.

## 4. A finite-parameter chart for the unrooted alternative

Fix $a<b<c$ with $C(c;a,b)$ and let $F=(a,b,c)$. For $H$ preserving $D^\circ$ the set
$$
W=\{a\}\cup\{x\notin F:D^\circ(ax|bc)\}
$$
is invariant under $H_{(F)}$. It is precisely the old child at the node of $a,b$ containing $a$: the three directions toward $a,b,c$ at this node are the two children and the exterior. On $W$ the old rooted relation on distinct arguments is $C(x;y,z)\iff D^\circ(cx|yz)$; repetitions use the equality convention. On $W\setminus\{a\}$ put
$$
E(x,y)\iff C(a;x,y).
$$
This is an equivalence relation, with classes the old child cones opposite $a$ at the nodes on its path within $W$. Indeed each $x\ne a$ lies in that opposite child at the node of $x,a$, and $C(a;x,y)$ says exactly that $y$ belongs to the same child. These descriptions follow by restricting to the finite rooted diagrams. In particular $H_{(F)}$ permutes the classes.

Fix one such pin-free class $U$, and let $K$ be the group on $U$ induced by those members of $H_{(F)}$ that send $U$ onto itself. We have
$$
G_U:=\operatorname{Aut}(U;C,<)\ \leq\ K\ \leq\ \operatorname{Aut}(U;C).
$$
The first inclusion uses extension by the identity. Also $A|U\cong A$ because $P|U\cong P$ and every basic relation depends only on the old finite diagram.

**Chart lemma.** The CSP of any expansion of $A|U$ by finitely many $K$-orbits reduces in polynomial time to the CSP of $A$.

For a positive-arity orbit $Q$ choose a representative from $U$ and let $Q^*$ be its $H_{(F)}$-orbit, pp with pins. Then $Q^*\cap U^m=Q$, since an automorphism witnessing this membership carries a member of the class $U$ into $U$ and hence stabilizes that class. Replace each $Q$ by $Q^*$. To restrict all variables to a common chart, take a new variable $z$ and for every original variable $v$ impose $P^*(v,z)$, where $P^*$ is the $H_{(F)}$-orbit of a fixed increasing pair in $U$. A solution in $U$ extends by putting $z$ above all finitely many values, since $G_U$ is transitive on increasing pairs. Conversely all original values and $z$ are in one $E$-class, and the witness for any one such pair transports that **entire** class back to $U$ by a single member of $H_{(F)}$. This recovers a solution of the expansion. Zero-variable instances and nullary predicates may be handled directly. Finally remove the common pins as in §1. In particular this does not require the pp-definability of $U$ or an arbitrary union of orbits.

## 5. Local orientations and the conclusion

First suppose every member of $K$ is monotone, with either direction allowed.

* If all are increasing, $K=G_U$. The chart permits the three individual orbits $<,L,R$ on $U$, with $L(x,y,z)$ meaning $x<y<z$ and $C(x;y,z)$, and $R$ similarly using $C(z;x,y)$. Apply the order-only theorem to that expansion. Since the original CSP is a restriction and the expansion reduces back to it, this settles the case.
* If a decreasing member exists, use the single $K$-orbit $Q(l,x,y,r)$ represented by $l<x<y<r$ with tree $l((xy)r)$. It has exactly the indicated orientation and its global reversal, with the same rooted shape on the four labels, since $K$ contains $G_U$. Then
$$
\exists l,r\ \big[Q(l,x,y,r)\wedge Q(l,u,v,r)\big]
$$
holds exactly when $x\ne y,\ u\ne v$ and the two pairs have the same order sign. Necessity uses the order of $l,r$. For sufficiency in the increasing direction take a common old clade containing the four entries in $U$; graft $r$ exterior on its right and $l$ farther exterior on the left, inside $U$. This is a finite extension, also when entries of the two pairs coincide. Reflect for the decreasing case. Thus the chart can impose strict linear betweenness (compare $(x,y)$ with $(y,z)$), and disequality (compare a pair with itself). Enforce disequality among all distinct variables and use [Opatrný's NP-complete Total Ordering Problem](https://doi.org/10.1137/0208008); every finite linear order is realizable in $U$.

Now let $k\in K$ be neither increasing nor decreasing. There are two increasing pairs, one carried increasingly and the other decreasingly. Choose an old child cone $V\subset U$ containing both pairs, possible by finite extension above their finite diagram. Some $g\in G_U$ supported on $V$ carries the first pair to the second. Consequently $kgk^{-1}$ is supported on $k(V)$ and reverses the comparison of one pair there. Since $k$ preserves $C$, the image $k(V)$ is itself an old child cone in $U$.

We show that all finite choices of branch orientations are now possible inside each $K$-orbit of diagrams with fixed rooted shape. The order-preserving group $G_U$ is transitive on child cones of any one prescribed side (left or right), by transitivity on increasing defining pairs. In an arbitrary current finite diagram choose a branching node, let $S$ be its descendant labels, and choose a representative from each of its two children. There is an old cone of the same side as $k(V)$ containing $S$ and excluding all other labels: insert a branch of the prescribed side on the edge just above the selected node, or above the whole diagram at its root. Conjugate the localized map to this cone by $G_U$, then conjugate within the cone using its order-preserving automorphisms to reverse the two chosen representatives. All labels outside $S$ stay fixed and outside its convex support; since the rooted tree is preserved, reversing the representatives reverses the entire order of the two child blocks relative to one another. Orientations deeper inside them may also change, but ancestors and disjoint nodes do not. Proceed from the root down, always working in the current diagram. This realizes any desired orientations; a final member of $G_U$ identifies any two copies with the same ordered diagram. Repetitions are automatic by first considering distinct values.

Hence $A|U$ depends only on the unordered rooted diagrams. The unordered reduct $(U;C)$ is the generic unordered binary leaf structure: an unordered finite extension admits a plane orientation extending any prescribed orientation of its old part, by orienting the newly added nodes. Thus $A|U$ is a first-order reduct of that structure, by the finite diagram tables, and the [Bodirsky–Jonsson–Pham binary phylogeny dichotomy](https://arxiv.org/abs/1503.07310) applies directly. This completes the proof. No closure assumption on the induced group $K$ is needed.
