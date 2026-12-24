# The sharp primitive labelled orbit bound

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r437.md). This is not peer review or formal verification.

Proposed proof, not externally verified.

## 1. Statement

For a permutation group $G$ on an infinite set $M$ let $F_n(G)$ count orbits on **ordered injective** $n$-tuples. Write HH for highly homogeneous, i.e. transitive on sets of each finite size.

**Theorem.** If $G$ is primitive and not HH, there is a polynomial $p$, positive on the positive integers, such that
$$
 F_n(G)\ \ge\ \frac{2^n n!}{p(n)}\qquad(n\ge1).
 \tag{1}
$$
The base two is optimal.

This is the labelled conjecture following Theorem 4.6(b) in [Peter Cameron, *Aspects of infinite permutation groups*, p. 23](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/stand.pdf#page=23). The earlier labelled exponential improvement over factorial is due to Merola. The analogous **set** count in part (a) is a different question: see in particular [Simon](https://arxiv.org/abs/1810.06531) on the unstable case. One cannot simply multiply set-orbit bounds by $n!$ in the absence of rigidity. We use Simon on auxiliary linearly ordered sets, construct actual locally supported subgroups by stabilization and close the remaining case by an analysis of their rank-three actions. We reproduce the necessary ordered-chart and tree arguments in full; no companion draft is presupposed.

Call an infinite action *slow* if it fails to have a bound (1) for **any** such polynomial. It is necessarily oligomorphic: $F_j$ is nondecreasing by truncation, and any finite prefix in (1) can be accounted for by rescaling $p$. Put
$$
 L=\ell(G):=\liminf_{n\to\infty} (F_n(G)/n!)^{1/n},
 \quad \varphi=(1+\sqrt5)/2,\quad
 W_J(z)=\sum_{j\ge1}\frac{F_j(J)}{j!}z^j
$$
for any finite or oligomorphic action $J$, with impossible tuple lengths contributing zero. Slowness implies $L\le2$, and any $L<2$ implies slowness.

In proving the theorem we may work in countable degree. In the oligomorphic case name all injective-tuple orbits by relations, and take a countably infinite subset meeting each orbit and realizing over every tuple in it every possible one-point orbit extension. This is built in countably many rounds of adjoining witnesses. By back-and-forth, automorphisms of the induced structure have exactly the original orbit partitions restricted to the subset. This preserves both (non-)HH and primitivity: invariant equivalences are unions of pair orbits, and the equivalence axioms are tested on at most three points, with all original types still present.

## 2. Setup for slow actions

For §§2–4 assume $G$ is slow, not necessarily primitive. Replace $G$ by its closure in the topology of pointwise convergence; no finite tuple orbits change. For $X\subseteq M$ use $G[X]$ for the subgroup acting identically off $X$, identified when convenient with its induced (closed) group on $X$.

An open subgroup $H$ contains a pointwise stabilizer $G_A$ for a finite tuple $A$ of length $d$. Its tuple counts satisfy
$$
 F_n(H)\le(n+1)^d F_{n+d}(G),\qquad \ell(H)\le L.
 \tag{2}
$$
Record coincidences with $A$ and prepend $A$ without repetitions to the remaining entries, using monotonicity of $F_j(G)$ in $j$. Shift the liminf subsequence down by $d$. Moreover $H$ is slow: any bound (1) for $H$ transfers back to $G$ on replacing $n$ by $n-d$, costing only a polynomial. Induced actions on infinite invariant parts and quotients inherit these bounds and slowness by taking representatives. The stabilizer of finitely many nodes of such a quotient is open since one may fix representatives.

Here and below use the canonical structure naming all tuple orbits of a closed oligomorphic group, so invariance under a finite parameter stabilizer is exactly definability over those parameters. We use:

* [Simon, Theorem 1.3 and Fact 2.6](https://arxiv.org/pdf/1810.06531#page=2); for the latter see also [Simon, Theorem 5.13](https://arxiv.org/pdf/1807.07949v3#page=16).
* [Bodor–Braunfeld–Hanson, §§3.1–3.2](https://arxiv.org/pdf/2509.12656#page=6), abbreviated BBH.
* [Cameron, Theorem 4.4](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/stand.pdf#page=20): the closed HH groups in countably infinite degree are the symmetric, linear-order, betweenness, circular-order and separation groups.

A *chart* consists of an open $H\le G$, an invariant domain $X\subseteq M$ and an invariant equivalence with classes $X_v$ indexed by an infinite linear order $V$ on which $H$ acts transitively and order-preservingly. Write $H_v$ for the stabilizer of the node, not pointwise on its fibre. A group of finite lower rate whose structure is not monadically stable has a chart: non-NIP and the stable but not monadically stable cases both force infinite rate by BBH Fact 3.17 and Lemma 3.19. In the NIP unstable case Simon gives a parameter-definable map on a set of single real elements onto an infinite linear order; take a parameter-stabilizer orbit with infinite image. The monadically stable case has entire exponential generating function by BBH Theorem 3.6, and in infinite degree contains a nonidentity finitary permutation: by BBH Fact 3.3 use the first wreath product of a nonempty finite action with the infinite symmetric group, swapping two whole finite copies, and carry this up the finite construction by supporting it in a single factor or copy.

We use composition counts: for nonnegative weights $b_j$, $b_1>0$, the total product-weight of ordered compositions of $n$ is
$$
 u_n=[z^n]\frac1{1-\sum_{j\ge1} b_jz^j}.
$$
The $n$th root tends to $1/r$, where $r$ is the supremum of real $s\ge0$ with $\sum b_js^j\le1$. For finite support scale the recurrence by $r^n$: after the initial terms this gives a convex combination of the preceding terms, bounded above and away from zero. For infinite support use finite truncations for the lower bound (at any $s>r$ some truncation already exceeds one), and evaluate at each $s<r$ for the upper bound.

## 3. Ordered chart lemmas

**Lemma 1.** In every chart the action on $V$ is transitive on increasing tuples of every given length. This remains true on adding arbitrary finitely many real points outside $X$ to the parameters.

**Proof.** The transitive action on $V$ must be primitive. Any nontrivial proper invariant equivalence has infinite classes, since the setwise stabilizer of a class is transitive there and order preserving. With finitely many classes each is cofinal, since a set of representatives can be moved above any bound by moving its minimum. We could realize arbitrary binary class words up to a bounded permutation of the classes. With infinitely many classes we could realize every composition into positive parts as the consecutive class sizes in increasing tuples with fresh class at each step. Indeed any prescribed finite number of points in a fresh class can be found above a bound by moving a finite array from sufficiently many classes above that bound. These give at least $2^n/O(1)$ increasing types; each gives $n!$ tuple orbits by reordering, contradicting slowness.

For the primitive action Simon's Theorem 1.3 excludes failure of high homogeneity: an invariant order precludes stability, and the remaining non-HH alternative has at least $2^n/p(n)$ set orbits for a polynomial $p$. Thus we have the assertion for $H$, and $V$ is dense without endpoints by transitivity on singletons and increasing pairs.

If for $y\notin X$ the group $H_y$ is not transitive on $V$, take a nonempty proper $H_y$-orbit $S_y$, giving well-defined columns $S_{hy}=hS_y$ indexed by $hy\in Y=Hy$. Membership in $S_y$ cannot alternate unboundedly along increasing lists. Otherwise every binary word is a subsequence of some such list of membership values, giving at least $2^n n!$ tuple orbits for the open $H_y$. Thus $V$ splits into a finite list of maximal convex pieces of constant membership, with at least two pieces.

Take the initial segment given by the first piece and, if it has a maximum, remove that maximum. This gives a nonempty proper initial segment without greatest element, called the cut of $y$. The construction is equivariant on $Y$. The cuts of $Y$ meet every open interval of $V$: choose points strictly bracketing one cut, then transport them to any two increasing points of that interval. Assign to $x\in X_v$ the cut $\{u:u<v\}$. Consequently every binary word can be realized by $X,Y$ points with strictly increasing cuts, by using successive disjoint open intervals. Membership and relative order are invariant under $H$, giving $2^nn!$ tuple orbits. This too is impossible. Thus $H_y$ still acts transitively on $V$; iterate, reapplying the first part each time. $\square$

Write $J_{v,H}$ for the action of $H_v$ on $X_v$. All these actions are conjugate within a chart.

**Lemma 2.** If there is a chart, $L\ge1$, and in each chart
$$
 W_{J_{v,H}}(1/L)\le1.
 \tag{3}
$$
In particular every fibre action is transitive. If $L<\varphi$, those on nonsingleton fibres are 2-transitive.

**Proof.** For a composition $j_1+\cdots+j_k=n$, choose $k$ increasing nodes, assign positions in their fibres in $n!/\prod_i j_i!$ ways and prescribe an internal tuple orbit per fibre, reading positions in increasing index order. These labels transport unambiguously through $H$, and are independently realizable by choices of points, without assuming independent group actions. Thus $F_n(H)/n!$ dominates the composition count for $W_{J_{v,H}}$. Use (2) and §2, including monotone passage from smaller arguments to $1/L$. If length one split, the first term is at least one since $L\le2$, and the second is positive, impossible. If length two splits, the first two give $L\ge\varphi$. $\square$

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

**Lemma 4 (no growth assumption; oligomorphicity suffices).** Suppose $G$ is primitive and not highly transitive. Then there is no nonidentity finitary permutation in $G$. If a parameter-definable 2-region has infinitely many pairwise disjoint translates, then (1) holds.

**Proof.** The union of the finite point-stabilizer orbits at $a$ is finite by oligomorphicity and is just $\{a\}$ by primitivity: membership gives inclusion of these sets, by taking the finite union of the possible translates, and they have equal size. Thus the stabilizer of $a$ can move any finite set of other points off itself. Here we use the elementary avoidance rule for tuples of points in infinite orbits. Induct on length to find translates off any prescribed finite set. Take infinitely many translates with pairwise disjoint prefixes by induction; if the last entries of all but finitely many meet the forbidden set, one value occurs infinitely often. Move that value away by a single group element and discard the finitely many prefixes now meeting the forbidden set.

If a nonidentity finitary permutation existed, we could make its support and that of a conjugate intersect at precisely one point. The commutator is a single 3-cycle. The hypergraph of supports of its conjugates is connected by primitivity, so the generated group contains every finitary even permutation. Indeed adjoining a triple meeting a previous finite connected union in two points enlarges its alternating group to the new one by conjugation and inversion, using transitivity on unordered pairs. For a one-point intersection, first conjugate to replace the old point by another old point; conjugating one of these two triples by the other's cycle gives a triple with two old points and one new. This proves the assertion by induction and contradicts the hypothesis.

Hence two intersecting 1-regions meet infinitely. Otherwise for their intersection $T$ choose permutations $g,h$ supported in the respective regions moving $T$ off itself by avoidance. Their commutator $ghg^{-1}h^{-1}$ acts by the cycles $(a,ga,ha)$ for $a\in T$ and trivially elsewhere, impossible. Two intersecting $k$-regions then have $k$-region union: move the tuple entries in the first into the infinite intersection, then move all within the second. The same proof works for highly homogeneous supported actions using sets. For any region the connected components of its translates form an invariant equivalence, so every finite set is contained in a finite connected union of translates. In particular, existence of a $k$-region implies global $k$-transitivity; possible $k$ are bounded.

Two $k$-regions $X,Y$ with proper overlap (they meet and neither contains the other), for $k\ge2$, have $(k+1)$-region union. Take a labelled $(k+1)$-tuple. Put its last entry in $Y$ using $X$ if needed, and ensure some other entry is in $X\setminus Y$. For the latter, if all are now in $Y$, use 2-transitivity there to put the last in $Y\setminus X$ and another in the intersection, then move that other into $X\setminus Y$ using $X$. There are now at most $k$ entries in $Y$. Use $Y$ to put the last at a fixed point of $Y\setminus X$ and all other entries in $Y$ into the intersection. Finish using $X$ to match the first $k$ entries to a fixed ordered tuple there.

Let $F$ be the given 2-region. We first obtain a parameter-definable coinfinite 2-region $U$ containing a proper translate of itself. Use $F$ if it has this property. Otherwise no translates of $F$ are properly nested. Each translate meets only finitely many members of a fixed disjoint sequence of translates: except where its defining parameters meet a member, the supported group on the member preserves the translate, forcing disjointness or containment of the member. This makes every finite union of translates coinfinite. Maximize $k$ among such finite unions that are $k$-regions, and let $U$ be such a union for this $k$. Its translates are laminar (disjoint or nested), as proper overlap raises $k$. Without proper nesting this would give an invariant nontrivial partition, impossible.

Maximize $k$ now among all $k$-regions contained in $U$. We may choose a witness properly contained in $U$, using its proper translate if necessary. The orbit $\mathcal L$ of that witness under the setwise stabilizer of $U$ is laminar again. Every pair in $U$ is covered by a member, and every ordered pair is separated by one containing its first but not its second point, by 2-transitivity. In particular $\mathcal L$ is not a chain. A member containing one point of each of two disjoint members contains both, so every member contains two disjoint members by transport.

Realize any rooted full binary hierarchy on $n$ labelled leaves by placing the two children recursively in disjoint submembers and choosing points at the leaves. Nonempty traces of $\mathcal L$ on the resulting ordered tuple are precisely the tree clusters. Indeed each cluster is a trace, and any trace is compatible with every cluster by nesting or disjointness: if its least containing cluster is internal, the trace meets both children and hence contains both. The hierarchy is thus invariant under the setwise stabilizer of $U$, which is open by definability. There are $(2n-3)!!$ such labelled hierarchies, by inserting a new leaf on an edge or above the root and inverting by deleting it and suppressing its parent. Since
$$
 \frac{(2n-3)!!}{n!}=\frac{1}{n2^{n-1}}\binom{2n-2}{n-1}\ \ge\ \frac{2^{n-1}}{n(2n-1)},
$$
this gives (1) first for the stabilizer, then for $G$ by (2). $\square$

**Corollary 5.** If $G$ is primitive and $L<\varphi$, then $G$ is highly homogeneous.

**Proof.** Suppose otherwise. The monadically stable case is impossible by the finitary observation in §2. Take a chart. Singleton fibres give a supported highly homogeneous domain by Lemma 3, hence global high homogeneity by the connected-union argument in Lemma 4. Nonsingleton finite fibres give finitary elements. An infinite fibre is a parameter-definable 2-region by Lemma 3 and has infinitely many disjoint translates in its chart. Lemma 4 gives the contradiction. $\square$

## 6. Nested charts and the exact small-arity obstruction

Assume now for a contradiction that $G$ is slow, primitive and not HH. By §§2–5 there is a chart. In **every** chart, singleton fibres are impossible by Lemma 3 and the supported HH argument in Lemma 4, and nontrivial finite fibres are impossible by the finitary obstruction. Every fibre $B$ has an infinite transitive supported group $J=G[B]$, oligomorphic, satisfying
$$
 W_J(1/2)\le1,
 \tag{5}
$$
and $J$ is neither HH nor 2-transitive, by Lemma 4 applied in the ambient group (the sibling fibres are disjoint translates).

Such a $J$ has its own chart, since $\ell(J)\le2$ by (4) and a finitary permutation there is impossible. More precisely, the non-NIP and stable non-monadically-stable cases are excluded as in §2 by finite lower rate, monadic stability by the finitary consequence of BBH, and we use Simon in the remaining case. Choose the chart domain $X\subseteq B$ to be a single orbit of $J_b$ for a finite tuple $b$ of points of $B$, with infinite ordered image. **This is also a chart of $G$.** Indeed the domain and the preorder are definable over finite parameters in the ambient structure by the last observation of §4. Their joint stabilizer in $G$, intersected with the setwise stabilizer of $B$ and pointwise stabilizer of $b$, is open and contains $J_b$ (extended by the identity). Thus it still acts transitively on the ordered nodes. In particular all the same fibre conclusions apply to the new fibres. It would not suffice simply to assert that (5) makes $J$ slow.

**Lemma 6.** In every chart the group $J=G[B]$ of each fibre has exactly two orbits on ordered distinct pairs and preserves a unique proper nontrivial equivalence relation. Its two orbits are the same-class and different-class pairs.

**Proof.** $F_2(J)\ge2$. If $F_2(J)\ge3$, then $F_3(J)\ge9$ by [Applegate–Cameron, *Orbits on $n$-tuples*](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/orbitpaper.pdf), contradicting (5) already at length three. Here is the needed count. Let $r,s$ count the finite and infinite suborbits other than the fixed point for a one-point stabilizer, so $r+s=F_2(J)$ and $s\ge1$. The point and its finite suborbits form a finite block by the inclusion and equal-size argument of Lemma 4. Triples in one block contribute at least $r(r-1)$ types by choosing different finite suborbits at the first point; two-block triples at least $3rs$ by choosing the solitary position and the finite and infinite suborbits at the first member of the repeated block. Three-block triples give at least $s^2$ by prescribing the infinite suborbits at the first point, avoiding the previous finite blocks. Sum to get at least $(r+s)^2$.

Thus $F_2(J)=2$. Reversal either interchanges the pair orbits, giving a tournament, or fixes them, giving a nonconstant graph. In the tournament case Ramsey gives transitive subtournaments in every size, yielding $F_n(J)\ge n!$ for every $n$. Equality is forced termwise in (5); these transitive-tournament labellings exhaust all types. Hence $J$ is HH, impossible.

If $J$ is imprimitive, each proper nontrivial invariant equivalence must have the form claimed, uniquely since the complements on distinct pairs cannot both define equivalences. Suppose instead that $J$ is primitive. In the graph just obtained, both the graph and its complement are connected by primitivity. There are no twins: being equal or being interchanged by a transposition preserving the graph is an invariant equivalence, universal only for a constant graph.

Use the nested chart above and take any one of its fibres $T\subsetneq B$. This is a graph module: $G[T]\le J$ is transitive there and fixes everything else. Hence there is both an edge and a nonedge inside $T$, since otherwise it would consist of twins. Among exterior points let $Y$ be those adjacent to all of $T$ and $Z$ those adjacent to none. Both are nonempty and $Y\times Z$ contains both an edge and a nonedge: each failure would disconnect the graph or its complement.

Consequently all eight labelled graphs on three vertices occur (take two in $T$ and one outside). Taking two in $T$, one in $Y$ and one in $Z$ realizes the triangle plus isolated point, three-vertex path plus isolated point, triangle with a pendant edge and three-edge star. These give respectively $4,12,12,4$ labelled graphs. Ramsey adds at least one of the complete and empty four-point graphs. Therefore
$$
 W_J(1/2)\ \ge\ \frac12+\frac28+\frac8{48}+\frac{33}{384}
 =\frac{385}{384}>1.
$$
This contradiction proves the lemma. $\square$

## 7. The quotient case

Fix a fibre $B$, group $J$ and nested chart $X\subseteq B$ as in §6. Let $E$ be the invariant equivalence on $B$ from Lemma 6. For every fibre $T$ of the nested chart write $U=G[T]\le J$. It too has the description of Lemma 6. Either $T$ lies in one $E$-class or it is a union of at least two entire $E$-classes: an $E$-mate outside $T$ forces the first alternative by transitivity of $U$. The choice between the alternatives is uniform by transitivity of $J_b$ on $X$.

Suppose first that the second alternative holds. The restriction of $E$ to $T$ is the unique proper nontrivial equivalence of $U$; thus the induced action on $T/E$ is 2-transitive. Let $Q$ be the closure of the action of $J$ on $B/E$. It has infinite degree by the infinitely many sibling fibres, and is 2-transitive. We have
$$
 W_Q(z+z^2/2)\ \preceq\ W_J(z)
 \tag{6}
$$
coefficientwise. Partition label positions into parts of size one or two, order the parts by first position and prescribe an orbit of the resulting ordered list of distinct $E$-classes. All are realizable, since each class has size at least two, and different data cannot be identified. The factorial in $W_Q$ removes the orderings of the parts as required. Thus $W_Q(5/8)\le1$ and
$$
 \ell(Q)\le8/5<\varphi.
$$
By Corollary 5, $Q$ is HH. Since the supported action on $T/E$ is 2-transitive and fixes infinitely many exterior classes, $Q$ is the full symmetric group. In the other four HH groups, fixing three exterior points pointwise preserves a linear order on the remaining points, by fixing orientation and cutting at a fixed point when needed.

On $B/E$ define $R$ to hold on classes in $X$ with the node of the first strictly below that of the second, and to be false otherwise. This relation is invariant under $J_b$. For $c\in Jb$ put $R_c=gR$ when $gb=c$; this is well-defined and equivariant. Choose $m$ disjoint pairs of classes with $R$ true in one direction only, and fix real representatives of their $2m$ entries. All $2^m$ lists of truth values on these ordered pairs occur among $R_c$, by lifting arbitrary combinations of pair reversals on the chosen classes via the dense image of $J$ in $Q$. Append to the fixed representatives $m$ independently chosen tuples $c$. Their $m$ lists are invariants of this whole tuple's $J$-orbit, by equivariance and the invariant $E$. Thus on tuples of length $N=m(2+|b|)$, allowing repetitions, there are at least $2^{m^2}$ orbits. But recording the equality pattern and the orbit on distinct entries bounds the number by $N^N F_N(J)\le N^N 2^N N!$, impossible for large $m$. This uses no splitting of the action over the classes.

## 8. The class case

It remains that $T$ lies inside a single $E$-class $A$. Put $K=J_{\{A\}}|_A$, which is 2-transitive by Lemma 6, and
$$
 U=G[T]\le N=G[A]\triangleleft K
$$
with the natural identifications. We prove that $N$ is 2-transitive; this does not follow merely from normality.

Colour ordered distinct pairs of $A$ by their $N$-orbit. The group $K$ permutes the colours. On $T$ at most two colours occur, since $U$ has the two orbits of Lemma 6. They are symmetric, and hence all colours on $A$ are symmetric by 2-transitivity of $K$. Every $K$-translate $T'$ of $T$ is a module for this colouring: for an outside point, its pairs to all points of $T'$ have a common colour, by the transitivity of the corresponding conjugate of $U$ inside $N$.

If two colours occur on $T$, choose $x,y$ there in different classes of its internal equivalence. Choose a translate $T'$ on which $x,y$ instead lie in the same internal class, by 2-transitivity of $K$. Take $x'\ne x$ in the internal class of $x$ in $T$. It distinguishes $x$ from $y$ by colour, hence must lie in $T'$ by the module property. But there it cannot distinguish them, a contradiction.

Thus every translate is monochromatic. Two intersecting translates have the same colour: use a common pair, or, if the intersection is just $x$, choose $u,v$ respectively in the two differences. The colour of $uv$ equals both the colour of $xv$ and that of $ux$ by the two module properties. As any two points are in a translate by 2-transitivity of $K$, the intersection graph of the translates is connected. Hence all pairs have the same colour, as claimed.

Now $A$ is a parameter-definable 2-region of $G$: the equivalence is definable with parameters by §4, and we can name one point for the class. There are infinitely many disjoint translates by moving $B$ to its siblings. Lemma 4 contradicts slowness and proves (1). $\square$

## 9. Sharpness

For completeness, use the standard binary branching leaf structure (compare [Bodirsky–Jonsson–Pham, §3.2](https://arxiv.org/pdf/1408.2554#page=5)). Take as points the finitely supported maps $\mathbb Q\to\{0,1\}$. For distinct $x,y$ let $h(x,y)$ be the first rational where they differ. On distinct triples use the relation
$$
 C(x,y,z)\iff h(y,z)>h(x,y)=h(x,z).
$$
Each finite tuple of distinct points determines a rooted full binary hierarchy by recursively splitting its leaves at the first coordinate where they differ. The relation remembers exactly this labelled hierarchy: the cluster of the common ancestor of a pair $y,z$ closest to the leaves consists of the pair and those other $x$ for which $C(x,y,z)$ fails. Every internal cluster arises in this way.

Every one-leaf extension of the hierarchy is realized over the existing points. To insert the parent of the new leaf, choose a rational height strictly between the adjacent splitting heights on the required edge (unbounded at a leaf or above the root). Copy a representative of the child cluster up to that rational, take the opposite bit there and zero thereafter. This also works starting with a singleton, with no bounds on height. Thus back-and-forth gives homogeneity and the automorphism group has $F_n=(2n-3)!!$. It is 2-transitive, hence primitive, but not HH by the balanced and unbalanced shapes on four leaves. The factorial-normalized exponential rate is exactly two. $\square$
