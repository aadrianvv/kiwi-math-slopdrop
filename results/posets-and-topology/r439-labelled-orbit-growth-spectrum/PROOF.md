# Labelled growth below the golden ratio: fibre groups and the whole spectrum

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r439.md). This is not peer review or formal verification.

Proposed proof, not externally verified.

## 1. Spectrum theorem

For a permutation group $G$ on a countably infinite set $M$ let $F_n(G)$ count orbits on ordered injective $n$-tuples. Assume $G$ oligomorphic, i.e. all these numbers finite. We consider
$$
 L=\ell(G):=\liminf_{n\to\infty}\big(F_n(G)/n!\big)^{1/n},
 \qquad \varphi=\frac{1+\sqrt5}{2},\qquad t=1/\varphi.
$$
For a finite or oligomorphic permutation action $J$ on a nonempty set put
$$
 W_J(z)=\sum_{j\ge1}\frac{F_j(J)}{j!}z^j,
$$
interpreting impossible tuple lengths as giving zero. The following are the candidate actions:

* the one-point action and all finite 2-transitive permutation groups;
* the full symmetric group on a countable set, and the groups of the rational dense circle preserving its circular order, or preserving it up to reversal (separation).

In the infinite cases the corresponding functions are
$$
 e^z-1,\qquad -\log(1-z),\qquad
 \frac{-\log(1-z)+z+z^2/2}{2}.
$$
The last two counts follow by cyclic order of the labels, allowing reversal in the last case. Retain an action if $W_J(t)<1$, and let $\rho_J$ denote the unique positive root of $W_J(\rho_J)=1$ in the interval of convergence. All infinite candidates are retained: $-\log(1-t)=2\log\varphi<1$, since $\varphi^2<e$.

**Theorem.** If $L<\varphi$ then the liminf is a limit. The spectrum in $[0,\varphi)$ is exactly
$$
 \{0\}\ \cup\ \{1/\rho_J:J\text{ a retained action}\}.
 \tag{1}
$$
Its only accumulation point is $1/\log2$, approached from both sides.

This extends the labelled, factorial-normalized analysis through the ordered Bell rate to the next interval in [Cameron's 2007 spectrum questions, p. 2231](https://publications.mfo.de/bitstream/handle/mfo/3023/OWR_2007_37.pdf?isAllowed=y&sequence=1#page=59). This is not a claim beyond the stated range, nor a classification of unlabelled growth. We give the proof including the needed support and tree arguments, without assuming a previous proposed result.

Examples clarify the cutoff. A rational dense linear order of copies of $J$, allowing arbitrary order automorphisms and independent $J$-actions in the copies, has generating function $1/(1-W_J(z))$ including the empty tuple. Indeed partition the positions into nonempty ordered parts and choose their internal tuple orbits. The full symmetric group realizes zero on its own.

## 2. Setup for rates below two

For the local arguments of §§2–4 assume only $L<2$. Replace $G$ by its closure in the topology of pointwise convergence; no finite tuple orbits change. For $X\subseteq M$ use $G[X]$ for the subgroup acting identically off $X$, identified when convenient with its induced (closed) group on $X$. *Highly homogeneous* (HH) means transitive on finite subsets of each size.

An open subgroup $H$ contains a pointwise stabilizer $G_A$ for a finite tuple $A$ of length $d$. Its tuple counts satisfy
$$
 F_n(H)\le(n+1)^d F_{n+d}(G),\qquad \ell(H)\le L.
 \tag{2}
$$
Record coincidences with $A$ and prepend $A$ without repetitions to the remaining entries, using monotonicity of $F_j(G)$ in $j$. Shift the liminf subsequence down by $d$. Induced actions on infinite invariant parts and quotients inherit this bound by taking representatives. The stabilizer of finitely many nodes of such a quotient is open since one may fix representatives.

Here and below use the canonical structure naming all tuple orbits of a closed oligomorphic group, so invariance under a finite parameter stabilizer is exactly definability over those parameters. We use:

* [Simon, Theorem 1.3 and Fact 2.6](https://arxiv.org/pdf/1810.06531#page=2); for the latter see also [Simon, Theorem 5.13](https://arxiv.org/pdf/1807.07949v3#page=16).
* [Bodor–Braunfeld–Hanson, §§3.1–3.2](https://arxiv.org/pdf/2509.12656#page=6), abbreviated BBH.
* [Cameron, Theorem 4.4](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/stand.pdf#page=20): the closed HH groups in countably infinite degree are the symmetric, linear-order, betweenness, circular-order and separation groups.

A *chart* consists of an open $H\le G$, an invariant domain $X\subseteq M$ and an invariant equivalence with classes $X_v$ indexed by an infinite linear order $V$ on which $H$ acts transitively and order-preservingly. Write $H_v$ for the stabilizer of the node, not pointwise on its fibre. A group of finite lower rate whose structure is not monadically stable has a chart: non-NIP and the stable but not monadically stable cases both force infinite rate by BBH Fact 3.17 and Lemma 3.19. In the NIP unstable case Simon gives a parameter-definable map on a set of single real elements onto an infinite linear order; take a parameter-stabilizer orbit with infinite image. The monadically stable case has entire exponential generating function by BBH Theorem 3.21, and in infinite degree contains a nonidentity finitary permutation: by BBH Fact 3.3 use the first wreath product of a nonempty finite action with the infinite symmetric group, swapping two whole finite copies, and carry this up the finite construction by supporting it in a single factor or copy.

We use composition counts: for nonnegative weights $b_j$, $b_1>0$, the total product-weight of ordered compositions of $n$ is
$$
 u_n=[z^n]\frac1{1-\sum_{j\ge1} b_jz^j}.
$$
The $n$th root tends to $1/r$, where $r$ is the supremum of real $s\ge0$ with $\sum b_js^j\le1$. For finite support scale the recurrence by $r^n$: after the initial terms this gives a convex combination of the preceding terms, bounded above and away from zero. For infinite support use finite truncations for the lower bound (at any $s>r$ some truncation already exceeds one), and evaluate at each $s<r$ for the upper bound.

## 3. Ordered chart lemmas

**Lemma 1.** In every chart the action on $V$ is transitive on increasing tuples of every given length. This remains true on adding arbitrary finitely many real points outside $X$ to the parameters.

**Proof.** The transitive action on $V$ must be primitive. Any nontrivial proper invariant equivalence has infinite classes, since the setwise stabilizer of a class is transitive there and order preserving. With finitely many classes each is cofinal, since a set of representatives can be moved above any bound by moving its minimum. We could realize arbitrary binary class words up to a bounded permutation of the classes. With infinitely many classes we could realize every composition into positive parts as the consecutive class sizes in increasing tuples with fresh class at each step. Indeed any prescribed finite number of points in a fresh class can be found above a bound by moving a finite array from sufficiently many classes above that bound. Both counts cost normalized rate at least two: each increasing type gives $n!$ tuple orbits by reordering.

For the primitive action Simon's Theorem 1.3 excludes failure of high homogeneity: an invariant order precludes stability, and the remaining non-HH alternative has at least $2^n/p(n)$ set orbits for a polynomial $p$. Thus we have the assertion for $H$, and $V$ is dense without endpoints by transitivity on singletons and increasing pairs.

If for $y\notin X$ the group $H_y$ is not transitive on $V$, take a nonempty proper $H_y$-orbit $S_y$, giving well-defined columns $S_{hy}=hS_y$ indexed by $hy\in Y=Hy$. Membership in $S_y$ cannot alternate unboundedly along increasing lists. Otherwise every binary word is a subsequence of some such list of membership values, giving normalized rate at least two for the open $H_y$. Thus $V$ splits into a finite list of maximal convex pieces of constant membership, with at least two pieces.

Take the initial segment given by the first piece and, if it has a maximum, remove that maximum. This gives a nonempty proper initial segment without greatest element, called the cut of $y$. The construction is equivariant on $Y$. The cuts of $Y$ meet every open interval of $V$: choose points strictly bracketing one cut, then transport them to any two increasing points of that interval. Assign to $x\in X_v$ the cut $\{u:u<v\}$. Consequently every binary word can be realized by $X,Y$ points with strictly increasing cuts, by using successive disjoint open intervals. Membership and relative order are invariant under $H$, giving $2^nn!$ tuple orbits. This too is impossible. Thus $H_y$ still acts transitively on $V$; iterate, reapplying the first part each time. $\square$

Write $J_{v,H}$ for the action of $H_v$ on $X_v$. All these actions are conjugate within a chart.

**Lemma 2.** If there is a chart, $L\ge1$, and in each chart
$$
 W_{J_{v,H}}(1/L)\le1.
 \tag{3}
$$
In particular every fibre action is transitive. If $L<\varphi$, those on nonsingleton fibres are 2-transitive.

**Proof.** For a composition $j_1+\cdots+j_k=n$, choose $k$ increasing nodes, assign positions in their fibres in $n!/\prod_i j_i!$ ways and prescribe an internal tuple orbit per fibre, reading positions in increasing index order. These labels transport unambiguously through $H$, and are independently realizable by choices of points, without assuming independent group actions. Thus $F_n(H)/n!$ dominates the composition count for $W_{J_{v,H}}$. Use (2) and §2, including monotone passage from smaller arguments to $1/L$. If length one split, the first term alone gives $L\ge2$. If length two splits, the first two give $L\ge\varphi$. $\square$

## 4. From finite exterior parameters to actual support

**Stabilization principle.** Let a closed permutation group $H$ preserve a subset $S$. For every finite $D$ outside $S$ consider orbits on injective $j$-tuples in $S$ under $H_D$. Suppose for each $j$ the number is bounded independently of $D$. Then the orbit partition stabilizes as $D$ increases and its final value is the partition for $H[S]$.

Indeed maximize the finite number of parts; enlarging $D$ cannot then split them. For a simultaneous maximum at finitely many lengths take a union. Two tuples in the same final part admit matching one-point extensions in either direction: use an exterior $D$ at which the next length has stabilized and take an element of $H_D$ matching the original tuples. Back-and-forth gives a bijection on $S$ preserving the final tuple parts and making the desired match. Its extension by the identity lies in $H$ by closedness, since each finite restriction is realized upon fixing the indicated finite exterior set.

**Lemma 3.** For every fibre $B=X_v$ the supported action $J=G[B]$ is transitive and finite or oligomorphic, and
$$
 W_J(1/L)\le1.
 \tag{4}
$$
Thus if $B$ is infinite then $\limsup (F_j(J)/j!)^{1/j}\le L$. For a nonsingleton fibre and $L<\varphi$, $J$ is 2-transitive. Moreover $H[X]$ acts highly homogeneously on the nodes $V$.

**Proof.** Each $G[B]$ is contained in $H$: move $B$ by $H$ to a fibre missing a fixed finite $A$ with $G_A\le H$ and conjugate back. For a finite $D$ outside $B$, first stabilize as nodes those fibres meeting $D$ in $X$. The complementary open interval containing $v$ still has transitive action by Lemma 1, hence gives a restricted chart with domain the union of its fibres. Add $D$ as exterior real parameters by Lemma 1. We obtain the chart for $H_D$ on this interval: fixing the real points automatically fixes their nodes. Consequently $(H_v)_D$ on $B$ satisfies (3). In each length $j$ this bounds the number of orbits by $j!L^j$ independently of $D$. Apply stabilization with group $H_v$ and subset $B$ to obtain (4), first on every finite truncation. The transitivity conclusions follow as in Lemma 2.

Next use stabilization with group $H$ and subset $X$. For any finite exterior $D$ start with the chart for $H_D$. For a tuple in $X$ record its partition into fibres, ordered by node. The number of orbits with these data is bounded by the product of $j!L^j$ over the part sizes $j$. Indeed handle one fibre at a time in node order. After stabilizing the previous tuple entries, the open interval to the right of their nodes is a chart, by first fixing the nodes and then adding their real entries as exterior parameters. There is one choice of next node up to that action and at most $j!L^j$ choices of internal tuple orbit by (3). Thus the needed uniform finite bounds hold. In particular lists using just one point per node in increasing order always form one orbit by transitivity inside fibres. This persists for $H[X]$. $\square$

A useful extra consequence: any relation of fixed finite arity on $B$ invariant under $G[B]$ is definable in $M$ over finite parameters. Indeed $B$ is invariant under the open $H_v$, and each tuple partition for $G[B]$ is attained by fixing finitely many further parameters as above. The same holds with finitely many points of $B$ named by prepending them to the tuple.

## 5. A primitive obstruction by labelled trees

Here we give an elementary Jordan-set argument; compare [Neumann, Lemma 46.3 and the proof of Theorem 47.2](https://arxiv.org/pdf/2307.11564#page=96). A $k$-region means an infinite set on which the group supported there is transitive on **ordered** injective $k$-tuples.

**Lemma 4.** Suppose $G$ is primitive and not highly transitive. Then there is no nonidentity finitary permutation in $G$. If a parameter-definable 2-region has infinitely many pairwise disjoint translates, then $L\ge2$.

**Proof.** The union of the finite point-stabilizer orbits at $a$ is finite by oligomorphicity and is just $\{a\}$ by primitivity: membership gives inclusion of these sets, by taking the finite union of the possible translates, and they have equal size. Thus the stabilizer of $a$ can move any finite set of other points off itself. Here we use the elementary avoidance rule for tuples of points in infinite orbits. Induct on length to find translates off any prescribed finite set. Take infinitely many translates with pairwise disjoint prefixes by induction; if the last entries of all but finitely many meet the forbidden set, one value occurs infinitely often. Move that value away by a single group element and discard the finitely many prefixes now meeting the forbidden set.

If a nonidentity finitary permutation existed, we could make its support and that of a conjugate intersect at precisely one point. The commutator is a single 3-cycle. The hypergraph of supports of its conjugates is connected by primitivity, so the generated group contains every finitary even permutation. Indeed adjoining a triple meeting a previous finite connected union in two points enlarges its alternating group to the new one by conjugation and inversion, using transitivity on unordered pairs. For a one-point intersection, first conjugate to replace the old point by another old point; conjugating one of these two triples by the other's cycle gives a triple with two old points and one new. This proves the assertion by induction and contradicts the hypothesis.

Hence two intersecting 1-regions meet infinitely. Otherwise for their intersection $T$ choose permutations $g,h$ supported in the respective regions moving $T$ off itself by avoidance. Their commutator $ghg^{-1}h^{-1}$ acts by the cycles $(a,ga,ha)$ for $a\in T$ and trivially elsewhere, impossible. Two intersecting $k$-regions then have $k$-region union: move the tuple entries in the first into the infinite intersection, then move all within the second. The same proof works for highly homogeneous supported actions using sets. For any region the connected components of its translates form an invariant equivalence, so every finite set is contained in a finite connected union of translates. In particular, existence of a $k$-region implies global $k$-transitivity; possible $k$ are bounded.

Two $k$-regions $X,Y$ with proper overlap (they meet and neither contains the other), for $k\ge2$, have $(k+1)$-region union. Take a labelled $(k+1)$-tuple. Put its last entry in $Y$ using $X$ if needed, and ensure some other entry is in $X\setminus Y$. For the latter, if all are now in $Y$, use 2-transitivity there to put the last in $Y\setminus X$ and another in the intersection, then move that other into $X\setminus Y$ using $X$. There are now at most $k$ entries in $Y$. Use $Y$ to put the last at a fixed point of $Y\setminus X$ and all other entries in $Y$ into the intersection. Finish using $X$ to match the first $k$ entries to a fixed ordered tuple there.

Let $F$ be the given 2-region. We first obtain a parameter-definable coinfinite 2-region $U$ containing a proper translate of itself. Use $F$ if it has this property. Otherwise no translates of $F$ are properly nested. Each translate meets only finitely many members of a fixed disjoint sequence of translates: except where its defining parameters meet a member, the supported group on the member preserves the translate, forcing disjointness or containment of the member. This makes every finite union of translates coinfinite. Maximize $k$ among such finite unions that are $k$-regions, and let $U$ be such a union for this $k$. Its translates are laminar (disjoint or nested), as proper overlap raises $k$. Without proper nesting this would give an invariant nontrivial partition, impossible.

Maximize $k$ now among all $k$-regions contained in $U$. We may choose a witness properly contained in $U$, using its proper translate if necessary. The orbit $\mathcal L$ of that witness under the setwise stabilizer of $U$ is laminar again. Every pair in $U$ is covered by a member, and every ordered pair is separated by one containing its first but not its second point, by 2-transitivity. In particular $\mathcal L$ is not a chain. A member containing one point of each of two disjoint members contains both, so every member contains two disjoint members by transport.

Realize any rooted full binary hierarchy on $n$ labelled leaves by placing the two children recursively in disjoint submembers and choosing points at the leaves. Nonempty traces of $\mathcal L$ on the resulting ordered tuple are precisely the tree clusters. Indeed each cluster is a trace, and any trace is compatible with every cluster by nesting or disjointness: if its least containing cluster is internal, the trace meets both children and hence contains both. The hierarchy is thus invariant under the setwise stabilizer of $U$, which is open by definability. There are $(2n-3)!!$ such labelled hierarchies, by inserting a new leaf on an edge or above the root and inverting by deleting it and suppressing its parent. Their factorial-normalized rate is two by the central binomial estimate. Now apply (2). $\square$

**Corollary 5.** If $G$ is primitive and $L<\varphi$, then $G$ is highly homogeneous.

**Proof.** Suppose otherwise. The monadically stable case is impossible by the finitary observation in §2. Take a chart. Singleton fibres give a supported highly homogeneous domain by Lemma 3, hence global high homogeneity by the connected-union argument in Lemma 4. Nonsingleton finite fibres give finitary elements. An infinite fibre is a parameter-definable 2-region by Lemma 3 and has infinitely many disjoint translates in its chart. Lemma 4 gives the contradiction. $\square$

## 6. Canonical blocks below $\varphi$

From here assume $L<\varphi$. A nontrivial fibre means a nonsingleton fibre of any chart. By Lemma 3 its supported group $J$ is 2-transitive. In the infinite case it is primitive oligomorphic with $\ell(J)\le L$, hence HH by Corollary 5. The only 2-transitive HH option omitted from the list in §1 is betweenness: it has
$$
 W(z)=z+\frac{z^2}{2(1-z)},\qquad W(t)=t+1/2>1.
$$
This violates (4). Every listed action obtained from a fibre does satisfy $W_J(t)<1$, since $t<1/L$. The same inequality holds for the trivial one-point action.

**Lemma 6.** Distinct nontrivial fibres are disjoint.

**Proof.** Take the connected components of intersecting nontrivial fibres (as sets of points), adding isolated points. The partition is invariant since the family of charts is closed under translation. Each nonsingleton component $U$ supports a 2-transitive group. In fact any two sets with 2-transitive supported groups and nonempty intersection have such a union. The only extra case beyond the overlap argument of §5 is a one-point intersection. One can move any ordered pair into the first set: if both are in the second, put one in the intersection, move it into the first difference by the first group, then move the second to the intersection. If one starts in each difference, only the last step is needed. Iterate over a finite connected cover of the points in question.

Suppose a chart fibre $B$ is properly contained in its component. This is then true of every sibling fibre in the same chart. Fix finite $A$ with $G_A\le H$ for the chart. Any component containing a sibling must meet $A$: otherwise its 2-transitive support would preserve the chart, so transitivity would place it entirely inside the chart domain, and 2-transitivity would place it in one fibre because different nodes are ordered. Thus one component $U$ contains infinitely many sibling fibres.

The setwise stabilizer of $U$ contains a point stabilizer. Its induced group on $U$, after closure, is primitive by the supported 2-transitivity and satisfies (2); it is HH by Corollary 5. It contains 2-transitive actions supported in coinfinite subsets, the sibling fibres. Of the five HH groups only the full symmetric group allows this: in the other four the pointwise stabilizer of three exterior points preserves a linear order on the remaining points, by fixing the orientation and cutting at a fixed point if needed.

But $G[U]$ is a nontrivial closed normal subgroup of this symmetric group, by conjugation and closure. Hence it is the full symmetric group: commute a nonidentity element with a transposition it does not preserve, obtaining a nonidentity finitary element, then apply the 3-cycle argument of §5 using conjugates by the symmetric group. Transposing points in different sibling fibres away from $A$ now violates the chart, a contradiction. $\square$

Call the nontrivial fibres and remaining singletons *blocks*, with block set $D$. A singleton-fibre chart either lies inside one block, or consists entirely of singleton blocks. Indeed equality of blocks on its points is invariant under its primitive node action, so if it meets multiple blocks it meets each in at most one point. If they were nonsingleton, choose one missing the defining finite parameters and use its supported transitivity to move its point out of the chart, impossible.

Call the block sets of charts whose individual fibres are whole canonical blocks *patches*. Each has an ordered highly homogeneous action lifted by actual permutations supported in the union of its blocks (Lemma 3). Join blocks in a common patch, and denote the set of components on $D$ by $C$, retaining singletons.

**Lemma 7.** On each nonsingleton component of blocks there is a highly homogeneous action induced by permutations supported on its union of real points. The closed induced group $Q$ on $C$ has monadically stable orbit structure if $C$ is infinite.

**Proof.** Two patches cannot meet in a nonempty finite set $T$ of blocks. Suppose they do. For the first chart choose a finite parameter tuple $A$ whose pointwise stabilizer is contained in its open subgroup. Arrange that $A$ misses the blocks of $T$ by moving $A$ by the chart group, which does not change this property. Use the two supported lifts $g,h$ moving $T$ off itself and off the blocks of $A$, respectively within their patches. The commutator acts on blocks by $(b,gb,hb)$ for $b\in T$. It fixes all real points off the blocks of $T\cup gT\cup hT$: outside these blocks the two supports are disjoint and any uncancelled interaction would have to pass through a common block. More explicitly, for a point of the first patch outside $T\cup gT$, $h^{-1}$ fixes it and $g^{-1}$ takes it to a block outside the second patch, so $h$ fixes that image and $g$ restores it. For the second patch outside $T\cup hT$, the inverse $h^{-1}$ takes it outside the first, $g^{-1}$ fixes that image and $h$ restores it before $g$ fixes it. Thus the commutator fixes $A$ but moves a first-patch block out of that patch. This is impossible. The supported HH assertion follows by connected unions as in §5, matching finite block sets.

If $C$ is infinite then $\ell(Q)\le L$ by representative lifting. If its structure were not monadically stable, pull the parameter-definable map from §2 back to $M$ using real representatives for the finitely many parameters. With their stabilizer choose a domain orbit of infinite ordered image, giving a chart. It cannot lie in one block, since the map factors through $C$. Hence it is a patch of whole blocks. But all blocks of a patch lie in one component, the final contradiction. $\square$

## 7. Counting and accumulation

In a nonsingleton component $U$ of blocks, the internal groups $J=G[B]$ of the blocks $B$ are conjugate by Lemma 7. A singleton component must consist of one singleton block: every nontrivial fibre belongs to a patch. There are finitely many internal group types by oligomorphicity, because blocks containing points in a common point orbit are conjugate. Let $\mathcal J$ be a list of those occurring on nonsingleton components.

If there are no patches, $Q$ acts on the original points and $L=0$ with convergence, by Lemma 7 and §2. Otherwise put
$$
 U(z)=z+\sum_{J\in\mathcal J}\frac{W_J(z)}{1-W_J(z)},
 \qquad B_Q(z)=\sum_{k\ge0}F_k(Q)z^k/k!,\qquad F_0=1.
$$
Then coefficientwise
$$
 1+W_G(z)\ \preceq\ B_Q(U(z)).
 \tag{5}
$$
Indeed, on $j$ positions assigned to a given nonsingleton component, partition the positions into $k$ nonempty parts for the distinct blocks. There are at most $k!$ possible orbits for the block list under the component-supported group by high homogeneity; this factor is absorbed by ordering the parts. After matching the blocks, the remaining internal choices are bounded by the product of their $F_i(J)$ for the part sizes $i$, because each block has a whole separately supported group. This gives at most $j![z^j]W_J(z)/(1-W_J(z))$ choices. A singleton component contributes just $z$. Partition all positions into components, ordered by first position, and first match the $Q$-orbit of those components; their internal adjustments are independently supported. This gives (5), with the factorial in $B_Q$ compensating for the orderings of the parts of a set partition. No splitting of any extension or independent choice of global orientation signs is assumed.

The series $B_Q$ is entire by Lemma 7. Hence testing (5) at positive arguments below $\min_{J\in\mathcal J}\rho_J$ gives upper rate at most $\max_{J\in\mathcal J}1/\rho_J$. The reverse bound is exactly (4) for each contributing chart fibre. This proves convergence and (1), using the examples in §1.

Finally only finitely many retained finite 2-transitive actions do not contain the alternating group. On $m$ points the individual orbit sizes are at most $|J|$, whence
$$
 1>W_J(t)\ \ge\ \frac{(1+t)^m-1}{|J|}
 =\frac{\varphi^m-1}{|J|}.
$$
Use [Pyber's subexponential order bound](https://doi.org/10.1016/0097-3165(93)90053-B) for 2-transitive groups not containing the alternating group. For $S_m$ the series is $\sum_{j=1}^m z^j/j!$ and for $A_m$ ($m\ge4$) the last **two** coefficients double, since the pointwise stabilizer of $m-1$ points in $S_m$ is trivial. Both series tend locally uniformly to $e^z-1$, so for large $m$ both are retained and the roots tend to $\log2$. At $\log2$ the first sum is below one, the second above: even the extra last term dominates the entire omitted tail by the geometric ratio bound $(\log2)/(m+1)$. Thus the rates accumulate from both sides, and only there. $\square$
