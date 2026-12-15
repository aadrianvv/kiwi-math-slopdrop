# The primitive groups at exponential rate two

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r430.md). This is not peer review or formal verification.

Proposed proof, not externally verified.

## 1. Result and sources

For a permutation group $G$ on a countably infinite set $M$ write $f_G(n)$ for the number of orbits on **unordered** $n$-element subsets. Work with closed permutation groups in the pointwise convergence topology, equivalently with automorphism groups; in the oligomorphic case the structures are $\omega$-categorical. We write $G_A$ for the pointwise stabilizer of a tuple of parameters.

**Theorem.** Suppose that $G$ is closed and primitive and
$$
\limsup_{n\to\infty} f_G(n)^{1/n}\le 2.
\tag{1}
$$
If $G$ is not highly homogeneous, then, up to permutation isomorphism,
$$
G=\operatorname{Aut}(S(2))
\quad\text{or}\quad
G=\operatorname{Aut}^{\pm}(S(2)).
$$
Here highly homogeneous means transitive on subsets of each fixed finite size. The local order $S(2)$ is the tournament on a countable dense subset of a circle with no antipodal pairs, directing an edge from $s$ to $t$ if $t$ lies strictly within the positive half-turn from $s$. The second group also allows reversal of all edges.

This gives the classification asked for in [Braunfeld, Conjecture 4](https://arxiv.org/pdf/1910.04380v3#page=13), in the automorphism-group setting, or equivalently [Bodirsky–Bodor–Marimon, Conjecture 4.47](https://arxiv.org/pdf/2512.21278v2#page=41). There the orbit counts are between $2^n/p(n)$ and $2^n/q(n)$ with polynomial denominators. The lower bound drops out once high homogeneity is excluded. As always, if arbitrary not necessarily closed subgroups are allowed, the conclusion concerns **the closure**: a proper countable dense subgroup of an uncountable oligomorphic group has the same finite tuple orbits, and hence also the same primitivity and profile. One cannot require equality of the abstract subgroups without a closure convention.

The rate-two examples and the expectation of uniqueness are old; see [Simon, *On omega-categorical structures with few finite substructures*, introduction](https://arxiv.org/pdf/1810.06531#page=1), hereafter **F**. The starting point is the ordered-quotient and gluing method of F §§3–4. At the threshold itself the composition count for infinite fibres and the word count for dense colours no longer give contradictions. We use rigidity when either count saturates, then recover a locally two-coloured order and its global twisting. We do **not** establish a uniform gap above two.

Other inputs:

* [Braunfeld, Theorem 3.8 and the proof of Theorem 5.3](https://arxiv.org/pdf/1910.04380v3#page=10) for the stable case.
* [Braunfeld–Laskowski, *Characterizations of monadic NIP*, corrected text, Theorem 5.3](https://math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf#page=24), **only** the factorial growth conclusion, which survives the correction. See also their [corrigenda, Definition 1.1 and Theorem 1.2](https://math.umd.edu/~laskow/Pubs/Corrigenda.pdf#page=1) for **endless indiscernible triviality**. We make no use of the disputed four-colour well-quasi-ordering implication.
* Simon's linear-order theorem as stated for single real elements in [F, Fact 2.6](https://arxiv.org/pdf/1810.06531#page=5); see also [*Linear orders in NIP structures*, Theorem 5.13](https://arxiv.org/pdf/1807.07949v3#page=16) for one quasi-order.
* Simon, [*NIP $\omega$-categorical structures: the rank 1 case*, §3](https://arxiv.org/pdf/1807.07102v5#page=18), hereafter **S**. We use minimal **linear orders**, not a finite model-theoretic rank assumption on $M$. Specifically we use S Lemmas 3.1, 3.4, 3.5, and Proposition 3.12 with Remark 3.13 for cuts.

No finiteness hypothesis on relational arity, rosiness hypothesis or additional proposed proof is needed.

## 2. Preliminaries

Condition (1) implies oligomorphicity: for each fixed $k$, finiteness on some $n\ge k$ bounds the number of $k$-orbits by extending sets, then enumerating. Equip $M$ with its canonical relational structure naming every finite tuple orbit. This structure is homogeneous, has quantifier elimination, and has profile $f_G$. Invariance over finitely many parameters is equivalent to definability over them, also on each fixed tuple of interpretable sorts. Parameters can always be taken to be finite tuples of reals by using representatives. For each fixed such $A$, (1) holds also for $G_A$. Indeed an $n$-set together with the named tuple is coded by the union, of size between $n$ and $n+|A|$, with a polynomial number of ways of indicating the tuple and which of its entries are in the set.

Assume throughout that $G$ is not highly homogeneous. The stable case is excluded by Braunfeld: growth at most exponential would force monadic stability, and an infinite primitive hereditarily cellular structure is a pure set, as in the proof of his Theorem 5.3. The corrected growth theorem of Braunfeld–Laskowski applied to the canonical relational language gives monadic NIP. In particular the structure is NIP and we have this rule:

> If a sequence indexed by a linear order without either endpoint is indiscernible over each single member of a parameter set, it is indiscernible over the set together.

We will only need increasing sequences of single points, and finite parameter sets. By Simon's theorem there is a parameter-definable map from a set of real elements onto an infinite linear order. Restrict the domain to a single orbit over the defining tuple with infinite image.

Call such a map a **chart**:
$$
\pi:D\longrightarrow V,
$$
definable over a finite real tuple $A$, where $D$ is an orbit of $G_A$ on $M$ and $V$ is an infinite linearly ordered image, with the order also defined over $A$. Then $V$ is transitive and is a dense order without endpoints by S Lemma 3.1. We identify a point with its strict lower cut. By an internal cut we mean a nonempty proper initial segment with no greatest element. The order completion in this paper includes all internal cuts and **neither** end. We say a cut is over $T$ (including $A$) if it is invariant over $T$, equivalently its lower set is $T$-definable. Only finitely many cuts are over a fixed tuple, since there are finitely many orbits on $V$ over the tuple. Finite invariant sets of cuts are fixed pointwise by order.

Two elementary counting rules will be useful.

1. Binary words of arbitrary length need not violate (1), but three choices per letter do. In particular three disjoint parameter-definable colours with dense projections in the same nonempty open interval of a linear order of positions are impossible. Choose points in the prescribed colour sequence with strictly increasing positions; the word is recoverable up to the parameter stabilizer.
2. Ordered compositions of $n$ with one label for each possible part size already give $2^{n-1}$ patterns. If for **one** size $r\ge1$ a second label is available independently at each occurrence, the counts violate (1). The generating series of the resulting words is
$$
\sum_{j\ge0}\left(\frac{z}{1-z}+z^r\right)^j.
$$
It diverges at some positive $z<1/2$. Appending one extra fixed final part to these words gives the same contradiction.

We use primitivity in the usual transitive sense. For each point $x$, the real part of $\operatorname{acl}(x)$ is just $\{x\}$. In fact these finite real closures have the same size, and inclusion for points in one another's closure gives equality. Equality of the finite closures is an invariant equivalence and must be equality of points.

## 3. Highly homogeneous supported groups

For $F\subset M$ let $G[F]$ consist of the elements of $G$ fixing the complement of $F$ pointwise.

**Lemma 1.** There is no infinite $F\subseteq M$ on which $G[F]$ induces a highly homogeneous group.

**Proof.** Suppose there is one. For any translates $E,F$ of such a set meeting in an infinite set, the group supported on their union is highly homogeneous there: a finite subset of the union can first have its part in $F$ moved into $F\cap E$, and then is entirely in $E$. The same argument allows a previously obtained union in place of $F$.

If two translates meet in a nonempty finite set $T$, take $g\in G[F]$ and $h\in G[E]$ moving $T$ off itself. The commutator $ghg^{-1}h^{-1}$ has support $L=T\cup gT\cup hT$, acting on each triple $t,gt,ht$ as a 3-cycle, as one checks using the disjointness off $T$. A translate of $L$ can be made to meet $L$ in just one point. First move $L\cap F$ inside $F\setminus E$ with just one point in $gT$ and all other points outside $L$; then move $hT$ by $G[E]$ off $L$. The commutator of the original permutation on $L$ and this conjugate is a single 3-cycle, by the same calculation with a one-point overlap.

In a primitive group the translates of a three-point support form a connected hypergraph, since its components give an invariant equivalence. The conjugate 3-cycles generate the finitary alternating group. To recall the elementary argument, start with a triple and add triples meeting the union so far. A triple meeting in two points adds the new point to the alternating group by conjugating and taking inverses to obtain all cycles with that point and two old points. For a triple $(a,b,c)$ with only $a$ old, conjugate to replace $a$ by another old point $a'$. Multiplying one cycle by the inverse of the other gives a 3-cycle on $a,a'$ and one of $b,c$, reducing to the preceding case. This gives high homogeneity, a contradiction.

Thus nonempty intersections of translates are infinite. Their incidence components on points are again invariant and so there is only one. Every finite set of points lies in a finite connected union of translates, where the first argument gives high homogeneity. Again a contradiction. $\square$

## 4. Infinite fibres are impossible

Suppose a chart over $A$ has infinite fibres. All statements in this section concern its ordered image $V$.

**Step 1.** For every finite real tuple $T$ containing $A$, every $T$-definable subset of $V$ is a finite union of convex subsets. Otherwise it and its complement admit alternating sequences of arbitrary finite length. One can realize every composition with independent choices of either colour for the position of each part: choose positions in order with those colours and use the part size as multiplicity in its infinite fibre. These data are recovered from the set over $T$, contrary to the second counting rule. Consequently in any open gap between all the cuts over $T$, including the end gaps, the stabilizer $G_T$ is transitive on $V$ there. Indeed its finitely many orbits are definable and the finite sets of their convex boundaries are cuts over $T$.

**Step 2.** Every cut over $AB$, for any finite real tuple $B$, is the position $\pi(b)$ of an entry $b$ of $B$ in $D$.

There are no cuts over $A$ by transitivity. Add one real entry $e$ to a tuple $T$ containing $A$. If $d$ is a new cut, let $W$ be the open gap over $T$ containing $d$ in its completion. On the $G_T$-orbit $X$ of $e$ there is a $T$-definable cut map $s$ sending $e$ to $d$, by transporting the definable lower set. The image is infinite since otherwise $d$ would be fixed by order. Write $D_W=\pi^{-1}(W)$.

If $X$ is disjoint from $D_W$, use ordinary parts of every size from the fibres on $W$ and an alternative singleton part from $X$, ordered by its $s$-cut. Every such word is possible: use separated, increasing cuts of $s(X)$ for the marked singleton parts and place the intervening ordinary positions strictly between them, or beyond the extreme ones. These cuts are internal to the gap; choose all positions distinct. The part labels and order are recoverable, contradicting the second counting rule.

Otherwise $X\subseteq D_W$ and $\pi(X)=W$ by Step 1. If $d\ne\pi(e)$, reverse the order if necessary so that $s(z)>\pi(z)$ throughout $X$. Realize any composition with one fixed extra part at the end and a bit at each preceding singleton. At each part take a representative $z$ from $X$ and fill any remaining multiplicity in its fibre. For a singleton carrying a bit choose the **next** position above $\pi(z)$ but below $s(z)$, or above $s(z)$, as specified by that bit. At a nonsingleton choose any next higher position. Both choices at a bit are always possible in $W$. The bits are recovered from the singleton points and the following positions. This is again impossible. Thus $d=\pi(e)$, proving Step 2 by induction.

**Step 3.** Fix a fibre $F=\pi^{-1}(v)$. The tuple $A$ is outside $D$ by transitivity. If $B$ is any tuple outside $F$, Step 2 puts $v$ in an open transitive gap over $AB$. For every $r\ge1$, the subgroup fixing $AB$ and preserving $F$ setwise is transitive on $r$-subsets of $F$. Otherwise two orbit choices are available over every position of the gap, by transitivity. Use them independently as the two labels for a part of size $r$, in arbitrary compositions realized on increasing positions of the gap. The individual labels are recoverable: two subsets over $v$ not matched by the setwise stabilizer of its fibre cannot be matched even by $G_{AB}$ since the position is recovered from any one of their points. This contradicts the second counting rule.

This implies high homogeneity for $G[F]$ on $F$ itself, not just for the successive finite stabilizers. On injective $r$-tuples in $F$ the above groups have at most $r!$ orbits. Their partitions refine as more outside points are fixed. A finite outside tuple attaining the maximum number of parts therefore gives the common refinement for that $r$. These common partitions have the back-and-forth property: to extend a matching by one new entry, use the group for a tuple attaining the maximum at length $r+1$, which still permits the old matching. Thus any two $r$-sets in $F$ can be matched by a bijection of $F$ respecting all common partitions. Extended identically off $F$, it respects every finite tuple orbit in $M$ and hence is in $G$ by closedness. Lemma 1 gives a contradiction.

We have proved that every chart has finite fibres. More generally a definable surjection from a real subset to an infinite linear order cannot have infinitely many infinite fibres. Otherwise over the defining parameters one transitive real orbit has infinite intersection with infinitely many fibres, by oligomorphicity. Restricting to that orbit gives the excluded chart.

## 5. Clean charts and cuts

Every chart order $V$ now has topological rank one in the sense of S Definition 3.2. Otherwise an equivalence with infinitely many infinite convex classes would give an ordered quotient with infinitely many infinite real fibres, contrary to §4. Each transitive such $V$ is minimal. Here are some details on passing to parameters.

Given $T\supseteq A$, cut $V$ at all the finitely many cuts over $T$. In each resulting open gap $W$, every nonempty $T$-definable subset is dense. Indeed, its closure is definable and a finite union of convex sets by S Lemma 3.4. Any internal boundary in the gap would be a further cut over $T$. This also rules out an isolated singleton there. Thus the gap itself is minimal over $T$.

**One-cut observation.** Inside any such gap there is at most one cut over $T e$ for a given additional single real $e$.

If there were two, $d_1<d_2$, these two are given by $T$-definable functions of $e$ on its orbit. The functions take values in fixed interpretable sorts of definable cuts; we do not need the whole completion to be interpretable. By S Proposition 3.12 and Remark 3.13 on the minimal order $W$ over $T$, the orbit of $(d_1,d_2)$ meets any pair of separated open intervals in the indicated order. The cuts here are restricted to the gap, whose completion is the corresponding open interval of the completion of the full order. Thus for each $n$, we can take $n$ realizations of the orbit of $e$ with the first cuts in $n$ prescribed disjoint increasing intervals and the second cuts in any permutation of a further $n$ disjoint increasing intervals to their right. This is done individually, with distinct first cuts forcing distinct reals. The permutation is read off the set by ordering the two lists of cuts. This factorial lower bound over $T$ is impossible.

A chart is **clean** if there are no two disjoint parameter-definable subsets of its domain whose projections are both dense on one nonempty open interval. Some clean chart exists. If the starting chart is not clean, take witnesses and include their parameters and the endpoints of a smaller witnessing interval in a tuple $T$; use real representatives as necessary. In an open subgap over $T$, choose one $G_T$-orbit from each witness projecting densely there. Such orbits exist by the gap observation. Restricting to the first orbit and its image gives a clean chart over $T$: any further splitting on a subinterval, together with the second orbit, would give three dense colours. In this argument a dense suborder of a gap has the same internal completion as the gap, so density on an open subinterval can be tested in either order.

Fix a clean chart $\pi:D\to V$ over $A$.

**Lemma 2 (gaps).** For any finite real $T$ containing $A$, the points projecting inside any one open gap over $T$ form a single orbit over $T$. Every sequence of points whose projections are strictly increasing in that gap is indiscernible over $T$. Moreover every cut over $AB$ for any finite real tuple $B$ is over $A b$ for an individual entry $b$ of $B$.

**Proof.** Two different orbits over $T$ with projections meeting the gap would project densely there and violate cleanness. For tuples in increasing projection order, match them from left to right. Fixing the first point introduces only its own position as a cut **in that gap**, by the one-cut observation. The remaining points are in one new gap. Repeat, proving indiscernibility.

For the last assertion, if a cut over $AB$ were not over any individual $A b$, choose an interval around it avoiding all the latter finitely many cuts. There are no cuts over $A$ itself. Take a strictly increasing sequence of projections there, indexed by an endless order and having terms on both sides of the proposed cut. By what was just proved, a corresponding sequence of real points is indiscernible over each $A b$. By endless indiscernible triviality it is indiscernible over $AB$, a contradiction. $\square$

**Lemma 3 (the single point at a position).** For $x\in D$ the only real $b$ such that $\pi(x)$ is over $A b$ is $x$ itself. In particular a clean chart is injective.

**Proof.** For $v=\pi(x)$ let
$$
Z_A(v)=\{b\in M:v\text{ is over }A b\}.
$$
This set is finite. Indeed on any $G_A$-orbit contributing to it the map sending $b$ to its unique cut over $A b$ is equivariant, by the one-cut observation and absence of cuts over $A$. Its image is $V$ since it contains $v$. Its fibres are finite by §4. There are only finitely many orbits.

Choose $g\in G_x$ sending the finite set $(A\cup Z_A(v))\setminus\{x\}$ off itself, using Neumann's lemma and $\operatorname{acl}(x)\cap M=\{x\}$. Write $A'=gA$, $\pi'=g\pi$ for the conjugate chart map, $v'=\pi'(x)$, and $Z'=gZ_A(v)$. In particular $A\cap Z'=\varnothing$ and $Z'\cap Z_A(v)=\{x\}$.

If $b\in Z_A(v)$, then $x\in\operatorname{acl}(A b)$ by finiteness of the original fibre. So $v'$ is algebraic over $A'A b$ and thus fixed by order. Apply Lemma 2 to the conjugate chart with base $A'$: some member of $A$ or $b$ must be in $Z'$. This forces $b\in Z'$, hence $b=x$. Every point of the original fibre is in $Z_A(v)$, proving injectivity. $\square$

## 6. Completion by a second colour

Identify $D$ with $V$ in the clean chart. Each real gives at most one cut over $A$ together with that real. Those cuts at actual points of $D$ come only from the points themselves, by Lemma 3. On each further $G_A$-orbit giving a cut, the map from the orbit to its cuts is definable over $A$ and its image is dense in $V$ by S Lemma 3.5. Indeed the lower sets transport as a single definable family. Cuts given in different interpretable sorts are compared by inclusion of their definable lower sets in $V$; thus all the position comparisons for any fixed finite list of orbits are definable over $A$. There can be at most **one** further orbit $E$ of this kind, by the three-colour count with $D$.

If $E$ exists its cut map itself gives a transitive ordered chart. It is clean: a split into two dense colours on a subinterval, together with $D$, would give three. By Lemma 3 this cut map also is injective. Hence
$$
L=D\cup E
$$
is a linearly ordered subset of $M$ with one or two dense colours, given the order of its positions in the completion of $D$; take $E=\varnothing$ if absent. It is definable over $A$. There are no entries of $A$ in $L$.

We record the full conclusions for $L$.

* For any finite tuple $B$, all internal cuts of $L$ over $AB$ are precisely the points of $B\cap L$. Indeed the completions of $D$ and $L$ identify by density, and Lemma 2 and the construction give exactly this list.
* The complete orbit of any tuple from $L$ over $AB$ is determined by its colours, its equality and order pattern and its comparisons with $B\cap L$. For singletons this follows from Lemma 2 on each colour: each is a clean chart and the cuts for either dense order and for $L$ correspond, since the identifications of completions are equivariant over $A$. For tuples just add the earlier entries of the tuple to $B$.
* Every order and colour preserving automorphism of $L$ extended by the identity off $L$ belongs to $G$, by the preceding assertion with the outside points of each finite test tuple put into $B$.

If there were just one colour we would contradict Lemma 1. Thus both colours occur. In particular we have a chart on real points with all the internal freedom of a countable dense linear order with two dense colours. We use here the elementary back-and-forth fact that any finite colour-preserving increasing matching in such an order extends to an automorphism, also when we require it supported in an open interval containing that matching.

## 7. Overlaps

Use all translates of this last two-colour chart with their defining tuples and colours. These are countably many. They cover $M$ by transitivity. If a chart has more than one presentation, these can be kept as different charts.

Take two such charts $L,L'$ with parameter tuples $A,A'$. Their intersection is a finite union of disjoint open intervals of each, matched by the identity on the real points. Each matching either preserves or reverses order, and either preserves or interchanges the two colours. More precisely, the intervals in $L$ are whole gaps cut out by $A'\cap L$, and in $L'$ by $A\cap L'$.

Indeed let $x\in L\cap L'$. It belongs to neither parameter tuple. Take the two indicated gaps $I,I'$ about it. Its orbit $U$ over $AA'$ is exactly its colour inside $I$, and also exactly its colour inside $I'$. Thus $U$ is dense in both. The two orders on $U$ agree up to reversal since all increasing pairs in $U$ are conjugate over $AA'$. Align the orders there. If $y\in I\setminus U$, it determines an internal cut on $U$ and thereby one in $I'$. This cut in $L'$ is over $AA'y$, since $U$ is definable over $AA'$ and dense in $I'$. It is therefore a point of $L'$ among $A,A',y$, and the gap $I'$ excludes the first two possibilities. So it is $y$, and $y\in I'$ at the corresponding position. The reverse argument proves $I=I'$ as sets of real points. It also proves compatibility of orders and colours as stated.

**Lemma 4 (no doubled end).** At each of the two corresponding ends of a matched interval, at least one of the two chart orders runs out, meaning that the interval extends to that end of the chart.

**Proof.** Align the orders and consider the upper end. If it is internal in both charts, it is at $c\in A'\cap L$ and at $d\in A\cap L'$. In particular $d\notin L$. By §6 there is $\sigma\in G$ supported on $L$, increasing and colour preserving there, moving $c$ to a point $c'$ strictly inside the interval. It fixes $d$.

Take a sequence in the matched interval tending up to its end. Its image tends up to $d$ in $\sigma L'$ and up to $c'$ in $L$. The charts $\sigma L'$ and $L'$ have the point $d$ in common, so their order topologies agree on a common open neighborhood of $d$ by the overlap assertion. The image sequence must therefore converge to $d$ also in $L'$. But it is eventually inside the original common interval, where it converges to the internal point $c'$ in both original charts, a contradiction. The other end is identical. $\square$

## 8. The resulting manifold

Take the internal order completions of all charts, so each is a real line. For each matched interval glue the corresponding open intervals of the completions by the unique extension of the order matching (possibly reversing). This is an ordinary topological construction; no saturation of $M$ is required.

Here are the separation and compatibility details.

* A transition identifies precisely corresponding real points from $M$ on its domain and range, by the bijection on the dense chart intervals. The transitions satisfy the cocycle rule. In fact on a neighborhood where two successive transitions are defined, every original real point of the first chart there is also a point of the third chart there. The direct overlap is a union of open intervals with all internal boundary points actual elements of the first chart. No boundary can occur in this neighborhood, since those boundary points are **not** in the third chart. Density then puts the whole neighborhood in the direct overlap, and equality of the transitions follows on it by continuity. This includes a return to the same chart. Consequently the quotient introduces no further identifications within a chart or between two charts beyond the prescribed ones.
* Each chart maps homeomorphically onto an open subset of the quotient, since transitions are homeomorphisms on open domains. The graph of the transition for any pair of charts is closed in the product of the completed charts. There are finitely many open interval matches and a limit at the end of any one is impossible inside both charts by Lemma 4. It follows that two distinct points in the quotient, represented in any two charts, have disjoint open neighborhoods: take an open rectangle about their representatives missing the graph.
* There are countably many charts, so the space is second countable. Its chart incidence graph is connected, since reachability by finite chains of intersecting translates defines a $G$-invariant equivalence on $M$ with infinite classes, hence is universal. Intervals in the completions are connected, so the space is connected.

By the classification of connected second countable Hausdorff one-manifolds without boundary, the space $X$ is a line or a circle. The original $M$ is an injectively embedded dense subset in the set-theoretic sense, and a chart meets $M$ in exactly its original domain. The statement about the domain follows since every transition respects original points in both directions. The group $G$ acts by homeomorphisms of $X$, by transport of charts.

## 9. The two-colour cover and the full group

Over every completed chart take two copies, indexed by the colours. Glue them on each overlap interval according to its colour permutation. This is a two-sheeted covering $Y\to X$: the compatibility on triple overlaps follows on any small common interval by testing on its dense real points of both colours. There is a $G$-equivariant choice of one lift for each point of $M$, given in each chart by its colour. Here the action on the cover transports the colour names with the charts. The set of selected lifts is dense in $Y$, since both colours are locally dense.

If the cover were disconnected, its two components would give a nontrivial invariant equivalence on $M$, by asking whether two selected lifts lie in the same component. Both classes are nonempty and infinite by density. Thus the cover is connected. This excludes the line, and the connected double covering of the circle can be written
$$
\mathbb R/2\mathbb Z\longrightarrow\mathbb R/\mathbb Z.
$$
Equivalently, one can cut the base circle at a point, trivialize over the resulting interval, and see that its ends must be glued using the nontrivial permutation. The selected set $D_*$ in the upper circle is countable, dense and contains no antipodal pair.

Identify $M$ with $D_*$. Direct the edge $s\to t$ if $t\in(s,s+1)$ in the positive orientation. Every member of $G$ commutes on the cover with the antipodal involution and preserves or reverses orientation. Hence $G\le\operatorname{Aut}^{\pm}(S(2))$.

We verify the opposite inclusion for the orientation-preserving subgroup, rather than assuming that a locally two-coloured action has to be maximal. Every tournament automorphism extends to an orientation-preserving homeomorphism of the upper circle commuting with the antipode. Indeed extend it first to all antipodes by commutation. For any $s\in D_*$ the open half-circle $(s,s+1)$ contains exactly one point from each other pair and the choice is read from the edge with $s$. The order there is recovered from the pairwise edges: replacing just one endpoint of a comparison by its antipode reverses the half-turn relation, replacing both preserves it. This recovers the circular order of the dense set of points and antipodes, and hence gives the extension by completion. The same description, or ordinary back-and-forth on the two dense colours in a half-circle, shows that the tournament does not depend on the choice of $D_*$.

Let $h$ be such an extension of a tournament automorphism. It admits an increasing lift $H:\mathbb R\to\mathbb R$ with $H(s+1)=H(s)+1$ (the half-turn increment is positive and less than two). Interpolating linearly between the identity and $H$ gives a continuous path of such homeomorphisms on the cover. It need not preserve $D_*$ at intermediate times.

For any finite list of distinct selected points, follow its path under this interpolation. Their base projections remain distinct at all times. Locally in time, each moving point lies on one fixed sheet of a small open chart interval, with the base intervals pairwise disjoint. Take a finite subdivision of the time interval such that such neighborhoods work throughout each closed subinterval. At each internal subdivision point replace each moving lift by a selected point in the intersection of its neighborhoods on the two adjoining time subintervals; this is possible by density. At the two ends use the exact original and target selected points. At each step we can now map the earlier list to the later list by elements of $G$: for each point the two prescribed positions are in one chart interval and have the same colour there, so use §6 with support in that interval. The intervals at that step are disjoint. Compose the steps. This realizes $h$ on any finite list by an element of $G$, and closedness gives the required inclusion of $\operatorname{Aut}(S(2))$.

The full group allowing edge reversal has index at most two over the automorphism group, so the theorem follows. $\square$
