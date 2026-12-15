# Superrecursive first-order succinctness on planar graphs of maximum degree three

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

In [2004, §11, Problem 5](https://arxiv.org/pdf/math/0401307#page=39), Pikhurko, Spencer and Verbitsky asked about the succinctness function for planar graphs and graphs of bounded degree. Their [published formulation, p. 108](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=35), asks in particular about an analogue of their [Theorem 4.2](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=12) on planar graphs of maximum degree four.

**Theorem.** With the usual nonempty-domain convention, from a deterministic Turing machine $M$ on blank input one can effectively construct a graph sentence $\Phi_M$, with equality and adjacency only, having a prenex prefix $\forall^*\exists^*$, with the following properties.

* It has a finite model if and only if $M$ halts.
* If $M$ halts at time $t$, then **among all graphs, including infinite graphs**, it has exactly one model up to isomorphism. That model has more than $t$ vertices and is finite, connected, asymmetric, bipartite, planar and of maximum degree three.

Consequently even on the intersection of these graph classes there is no recursive bound for the order of a graph in terms of the length or quantifier depth of a shortest defining sentence. This is true even if the defining sentences are restricted to the indicated prenex fragment. In particular the analogue of Theorem 4.2 holds with one alternation on planar graphs of maximum degree three.

The point is not merely undecidability of finite satisfiability in a restricted graph class. We need an effectively specified sentence defining **one** graph when the machine halts, and must prevent extraneous infinite components. A local rectangular computation run once from a corner does not do that: another component could have no corner. We use a hierarchy of squares, with a machine simulation in each square at each scale. A finite square stops at an exceptional terminal tile. Only at that top scale must the machine halt; at all lower scales it must not. Every infinite component would have arbitrarily large nontop simulations.

The hierarchy uses the fixed-point method of [Durand, Romashchenko and Shen, §§2–3](https://arxiv.org/pdf/0910.2415#page=5). We give the construction needed here, including the free-boundary convention, the terminal exception, and uniqueness of the finite fillings. The machine to be tested is **not** the verifier used to implement the hierarchy.

## 1. The local hierarchy

A rectangle is a product of two nonempty integer intervals; intervals may be finite, one-sided infinite or doubly infinite. Orient the axes east and north. A local rule specifies legal stars, consisting of a cell's state and its four neighbor states, using a distinct missing symbol $\bot$ for each absent neighbor position. The alphabet and rule are finite. A boundary flag in a given direction must be true exactly when that neighbor is absent.

We need the following version of self-simulation. Suppose a finite payload alphabet $\Sigma$ has a specified element $\sigma_0$. Given a child position $(u,v)$ inside an $N$-by-$N$ block and a parent payload and terminal bit, a prescribed function gives the child payload. We only need a function comparing $u,v$ with $1,2,3$ and testing finitely many bits of the parent data, specified in Section 2.

**Hierarchy lemma.** There is a fixed $N=2^m>4$ and a finite local rule on rectangles satisfying the following.

1. Each state includes a payload and a terminal bit. A terminal cell is allowed only on a one-cell rectangle. There the only legal filling is a single specified terminal state with payload $\sigma_0$.
2. Every other legal rectangle has a partition into full $N$-by-$N$ blocks specified by coordinates in its states, aligned with all existing boundaries. The array of blocks decodes to a legal rectangle of the **same** rule. The cells of each block have the prescribed child payloads for its decoded parent.
3. Conversely any legal parent rectangle expands to a legal child rectangle of $N$-by-$N$ blocks, and with positions fixed the entire expansion is unique.

Here and below translating the coordinate origin of an interval does not change the structure. We describe the local implementation to justify in particular that repeated coarsening is legitimate at actual boundaries.

### Coordinates, flags, and messages

A regular cell has coordinates $u,v$ from $0$ to $N-1$. Along every present edge coordinates advance modulo $N$ in the appropriate direction and are unchanged in the transverse direction. A missing neighbor forces the coordinate to be at the corresponding end of its block. These conditions make each block complete: one can follow the steps within it, and adjacent rows and columns are aligned. On any side where the rectangle ends there is an aligned block side. The quotient is again a product of intervals.

A regular state also carries the following finite fields:

* its actual four boundary flags and payload;
* a broadcast consisting of the parent's four boundary flags, payload and terminal bit, constant across edges internal to the block;
* wire and verifier fields from a fixed finite alphabet described below.

For instance the child's west flag is set exactly when $u=0$ and the broadcast west flag is set. Use the corresponding rule for the three other directions. The child's payload must be the prescribed function of its coordinates and the broadcast. All of these tests are local. The terminal state is a separate single code: all four neighbors must be absent and it has no regular coordinate or hardware obligations. A regular cell cannot be alone by the boundary rules. Thus a terminal state in any rectangle forces it to be the one-cell rectangle.

Encode an elementary state in $\ell=2m+C$ bits using two $m$-bit coordinates and constant-size fields, including a tag for the terminal code and a separate missing code. Unused bits in special codes are fixed and unused encodings rejected. Here $C$ is independent of $m$: the computing device below is fixed, its program is written spatially rather than stored in every cell. Each side of a block supplies a word of $2\ell$ bits, one bit at each of $2\ell$ designated positions along it. Adjacent blocks must have matching bits on their common side. **At a physical boundary these bits are still present on the inside**, with no match required outside.

The intended word is a pair of elementary states, ordered west to east on a vertical side, south to north on a horizontal side. On an exterior side the outside entry is $\bot$. The block verifier checks that the four words parse in this way with a common nonmissing center, that the broadcast agrees with that center, and that the center and its four proposed neighbors satisfy the parent local rule, including the exact missing flags. Thus on a shared side both the center and neighbor codes are checked: a neighboring block must use that same pair in the same orientation. The actual boundary-flag tests above force the missing flags of the decoded center to be correct for the quotient rectangle. It follows that decoding gives a genuine legal parent array. Conversely the four words in every block are uniquely determined by the parent array including its boundaries.

### The fixed-point check

For precision, we spell out how one finite local rule can perform the check just requested on its own elementary states. Fix a deterministic universal tape machine with polynomial simulation overhead. Its accepting and rejecting configurations can be made stationary after returning the head to the initial position. The verifier layer in a block is the local space-time diagram of this fixed machine on an input consisting of

* an executable program string $p$, and the same string $p$ again as data;
* $m$, the broadcast, and the four side words.

Use a fixed self-delimiting format, with the four fixed-length words in successive intervals. The header, broadcast and word lengths and their positions are computable from $m$ and the length of $p$; the broadcast uses a fixed-width field. Prescribe the required bits of the program and header on the initial row. Prescribe broadcast bits from the cell's broadcast and word bits from wires. The machine must accept.

Here are implementation details ensuring bounded alphabet, local verification and uniqueness.

* Use the square with both coordinates from $N/4$ to $3N/4$ for the tape diagram. Start the head at horizontal coordinate $N/2$ on the bottom row, with the input starting there and blanks elsewhere. Overlapping triples of consecutive tape symbols, with the head and state incorporated into the symbol, let a cell check the next central symbol by the triple just below it. Check horizontal agreement of triples and fixed exterior blank padding. The initial configuration, deterministic step rule, and final acceptance at the starting column on the top row are star tests. Forbid head escape and use a unique inactive value outside the diagram.
* The input words can be brought to their four intervals on the initial row using one horizontal and one vertical bit track with crossings. For example number positions in a word from $j=0$ to $2\ell-1$. Put north and south contacts at the same columns $N/8+j$. Run each south bit vertically to row $N/8+j$, horizontally to its assigned input column, then vertically to the initial row. Use row $7N/8+j$ for the corresponding north bit, routing from the north side. Put the west and east contacts at the same rows $N/8+2\ell+j$, running horizontally to their input columns and then vertically to the initial row. Put the west word before the east word on the input. All input columns are distinct and in the central band for large $m$. Parallel pieces of the same track are disjoint, including the two horizontal portions at a common west/east row. At a crossing the tracks are independent; at a turn they must agree. Set every unused field to a fixed inactive value. The tracks are separate from the tape diagram. The assigned paths are computable from coordinates and the header layout, and equality along them and at contacts is local. In particular there are no uninitialized wires.
* With this hardware fixed, for any program string $p$ the local legality predicate $V(m,p;\text{star})$ just described is an ordinary algorithm running in time polynomial in $m+|p|$. It checks encodings, coordinates, flags, payloads, broadcast copying, the wire layout and bit equalities, and the tape constraints at the one indicated point. The initial-row test compares program bits with the appropriate bits of the argument $p$. It checks just **one local transition** of the fixed universal device, not the result of running $p$. Coordinates have $m$ bits; testing wire positions needs at most a scan of the $O(m+|p|)$ input positions. The tape alphabet and local transition table were fixed before this algorithm was written.
* Now take as $p$ a program that, given the data copy of a string $p'$, the parameter $m$, the broadcast and four words, checks the parsing and broadcast conditions above and runs $V(m,p';\text{decoded star})$. This program does not contain its own source as a literal. The initial-row prescription puts its actual source in both places, so it checks exactly $V(m,p;\cdot)$. On these inputs the running time, including universal simulation and head return, is polynomial in $m$ for fixed $p$. Choose $m$ large enough that the wiring fits and every such run takes less than $N/8$ steps and stays inside the tape interval. All bit strings of the four word lengths are covered, with malformed data rejected. This choice is effective, for instance by a bounded simulation on all inputs for successive $m$.

This fixes the finite local predicate $V(m,p;\cdot)$. Its legal arrays at the regular level have exactly the desired decoding property. For the converse, given a legal parent, insert the specified coordinate fields and broadcast, the unique side words, and their forced wire and tape fillings. Every simulation accepts. All fields are forced, since the special codes are fixed, the wiring has no free bits, and the verifier is deterministic. This proves the hierarchy lemma.

In particular any finite legal rectangle has size $N^b$ by $N^b$ for some $b\ge0$ and is unique at that size: coarsen until the sole terminal cell, then expand. An infinite legal rectangle coarsens indefinitely, since at least one axis remains infinite. Thus for every $i\ge1$ it contains full $N^i$-by-$N^i$ blocks with regular parents at level $i$.

## 2. Disjoint computations at every scale

We now choose the fixed payload rule. A payload is inactive, or active with five bits: first and last column, first and last row, and top. Use the inactive payload at the terminal. Put $D=\{2,3\}$. In the local child coordinates $(u,v)$ of Section 1 use these rules:

* At $u=v=1$ the child is active and both first and last in each direction. Its top bit is the parent's terminal bit.
* If $u,v\in D$ and the parent payload is active, the child is active with the same top bit. Its first-column bit is the parent's first-column bit conjoined with $u=2$; its last-column bit is the parent's last-column bit conjoined with $u=3$. Use $v$ for the row bits in the same way.
* All other children are inactive.

In a block whose side is $N^i$, the active positions started by its level-$i$ parent are the product of two copies of
$$
 I_i=\left\{N^{i-1}+\sum_{s=0}^{i-2}d_s N^s:\ d_s\in D\right\},
 \qquad |I_i|=2^{i-1}.
 \tag{1}
$$
Coordinates here start at zero in the block. Indeed both coordinates must have digit 1 at the starting step and lower digits in $D$ for all successive refinements. The first and last flags pick the extrema in (1) and the top flag records whether the level-$i$ parent was terminal. In a finite hierarchy every active position arises in this way, as can be seen by tracing its flags upwards to the first clause, since the terminal payload is inactive.

In particular a row active at scale $i$ cannot meet a computation of any other scale: the first digit outside $D$, read from the least significant digit of its row coordinate in the hierarchy, occurs at position $i-1$ and equals 1. The same holds for columns. This observation applies inside any full rank-$i$ block even in an infinite hierarchy: that first digit is already fixed by the block. Thus on each row of (1), consecutive active positions inside the block have only inactive cells between them, and likewise in the other direction. The first and last flags separate successive computations along a shared row or column of neighboring blocks.

Use a separate finite layer, **not** part of the self-simulation, to place an ordinary deterministic tableau of $M$ on each of these active grids. We use a one-way infinite tape, initially blank, with the head at its left end, one step moving by at most one position, and left moves at that end staying there. There is one halting state, made absorbing for extending a tableau. At side $s=2^{i-1}$ the rows are times $0,\ldots,s-1$ and the columns are the first $s$ positions. There is enough space since the head starts in the first position and moves by at most one per step.

The tableau constraints on the sparse grid are local in the original rectangle. Use one horizontal and one vertical signal, each with a separate blank signal value. Require agreements of outgoing with incoming signals on adjacent cells and blank at exterior sides. At an inactive cell each signal passes straight through, independently of the other. At an active cell use a triple of tape symbols $(l,z,r)$ with a possible head state in a symbol and a wall symbol at a missing side. The horizontal input and output are $(l,z)$ and $(z,r)$ except for blank signals at the first and last column respectively, with corresponding wall symbols there. Thus consecutive triples overlap. At the first row the vertical input is blank and the central symbol is the prescribed initial symbol, with the head in the first column. At later rows the input gives the central symbol. The vertical output is the deterministic new symbol from the triple, or a blank signal at the last row. These are finite local tests. The observed head positions never require a step off the right end before the last row, and ill-formed updates can be forbidden.

At every nontop active cell forbid a halting head. At a top active cell in the last row require that any head there be in the halting state. Initialization and determinism give exactly one head in every row, so this last condition forces halting in the top tableau. In a finite rectangle all signals are uniquely determined: within a computation they are forced by the initial row and the transitions, between computations they are blank by the endpoint tests, and an entire inactive line starts at a blank boundary. No value is left free on inactive cells.

We require **at the physical level only** that every hierarchy state be regular. Thus the one-cell terminal is allowed in the decoding, but not as a physical model. A finite legal rectangle has side $N^b$ with $b\ge1$. There is one top computation at scale $b$ and all smaller scales are nontop. It is legal if and only if $M$ halts at a time $t$ and
$$
 b=\min\{i\ge1: 2^{i-1}>t\}.
 \tag{2}
$$
Indeed the top tableau must reach halting, while all smaller ones end too early to reach it. At this $b$ the filling exists and is unique by Section 1 and the deterministic signal rules. In an infinite rectangle, for every $i$ there is a rank-$i$ block with a regular parent and hence a nontop computation of side $2^{i-1}$. These computations preclude **every** infinite rectangle when $M$ halts. This conclusion needs no uniqueness of a filling on an infinite rectangle.

## 3. From local rules to a unique structure

So far the rules have been described on actual rectangles. We explain why the first-order axioms need neither connectedness nor an unbounded reachability assertion to force the desired shape.

Use two directed binary relations, east and north, both loopless partial bijections, and one unary color per complete physical cell state, partitioning the universe. West and south mean the reversed relations. In addition to the local legal-star tests impose the following square rules on all four oriented directions:

1. Along an edge in one axis, availability of either step in the other axis is unchanged.
2. When two transverse steps are both available, the two orders of performing them lead to the same point.

For example, edges $C(v,w)$ and $B(v,u)$ in transverse directions require some $s$ with $B(w,s)$ and $C(u,s)$. Using the rules for reverse directions as well gives the availability equivalences. The cell colors include the four boundary flags; require each flag to describe exactly the absence of the indicated neighbor. Finally require exactly one point with both west and south absent.

**Why arbitrary components lift to rectangles.** Fix a point $v$ in a component. Let $I$ be the interval of integers $i$ for which $i$ east steps from $v$ can be performed, using west for negative $i$, and similarly $J$ for north. If an orbit cycles, its interval is doubly infinite. Availability propagation and commuting squares give a map
$$
 I\times J\longrightarrow\text{component},\qquad (i,j)\longmapsto X^iY^j(v),
 \tag{3}
$$
where $X,Y$ are the partial shifts. To see this explicitly, transport a finite horizontal walk along a vertical edge one square at a time. Each horizontal step remains available, its target still has the vertical edge, and its transported endpoint is the vertical translate. Transport also preserves failure of a next step, by the reverse rule. Iterating transports a horizontal walk along any finite vertical walk, and conversely. This gives (3) and shows that at every preimage the available directions are exactly those in the product of intervals. Steps back undo steps forward by partial bijectivity. The image is closed under all available steps and contains $v$, so is the entire component.

Pulling the states back gives a legal rectangle, since the tests use just the individual directions' states and absences. They do not test distinctness of the different neighbor positions. If both intervals are finite, the map is injective as well: the lengths of predecessor chains to the west and south ends recover the two coordinates. If an interval is infinite, even when the component itself is finite because of identifications, we get an infinite legal rectangle.

Consequently, when $M$ halts, every component must be a genuine finite rectangle, by the exclusion of infinite ones in Section 2. Each has a southwest corner, so the unique-corner requirement forces just one component. The rectangle and every color are determined by (2); conversely that rectangle satisfies all the rules. Every point is fixed by any automorphism, by its coordinates relative to the corner.

For the converse about **finite** satisfiability even when $M$ does not halt, take the component of the required corner in a finite model. At the corner the shifts have no predecessors on either axis. Neither forward orbit can repeat, by partial injectivity and the absence of a predecessor. Both intervals at this point are therefore finite. This yields a genuine finite legal rectangle, which by (2) requires halting.

All these axioms can be put in the prefix class $\forall^*\exists^*$ with equality. The partial bijection and partition constraints are universal, and square witnesses are existential after the universal variables. The flags permit universal prohibition of edges on missing sides. For a center, existentially supply the neighbors on the other sides, with the finite disjunction of allowed state lists. Partial bijectivity ensures these are the actual neighbors. The corner is a disjunction of unary colors, so existence and uniqueness cost only an existential and a universal clause respectively. Use the usual nonempty-domain convention.

## 4. A planar subcubic graph encoding

Number the cell colors $1,\ldots,B$. For each cell of color $c$ take a block with a core cycle of length 10, labeled in cyclic order for the construction by $0,\ldots,9$. Leave positions $0,1,2,4$ without attachments. At positions $3,5$ attach paths of respective lengths $c$ and $B+1-c$. At positions $6,7,8,9$ attach paths of length 10 whose terminal vertices are the east, north, west and south ports in that cyclic order. Paths have disjoint new vertices. Join an east port to the corresponding west port of the next cell, and a north port to the corresponding south port. Missing sides have no external port edge.

This graph has degree at most three. For a rectangle it is planar, by embedding each block in a small disk at the corresponding grid point with ports in the indicated cyclic order and running the external edges along grid edges. It is bipartite: color each even cycle alternately, extending along the paths, and reverse this local coloring on alternate cells of the checkerboard. Opposite ports in the same block have matching parities, so external edges have opposite colors. The graph of the finite rectangle is connected.

To see that no extra structure or symmetries have been introduced, use the quantifier-free ordered induced diagrams of the blocks. In the actual encoding the only 10-cycles are the core cycles: a cycle using an external edge would have to traverse a length-10 port path as well. In a proposed diagram the six attached positions must map to the six degree-three core positions. The remaining pattern, a run of three unattached positions and an asymmetrically placed fourth, fixes the cyclic labeling, with no possible reflection. The continuation of each attachment is forced. For a proposed color $c'$ in a block of color $c$, the two color paths require both $c'\le c$ and $B+1-c'\le B+1-c$. Thus the color and the entire ordered block are unique. In particular a graph automorphism induces a color- and direction-preserving automorphism of the grid and then fixes every vertex when the grid is rigid.

Require by first-order axioms that each vertex lie in such a diagram, intersecting occurrences agree as identical ordered blocks of the same color, and interblock edges run only between opposite ports of the corresponding axis, with at most one external edge per port. These conditions have universal-existential or universal prefixes. They characterize exactly encodings of the indicated colored partial shifts; no embedded plane drawing is assumed in the logic. To translate the clauses of Section 3, universally quantify the block diagrams of all universal variables and guard by their quantifier-free descriptions. For the required existential variables guess their whole block diagrams. Edge tests on the structure are port adjacencies, equality compares the position-zero vertices and color tests are determined by the diagrams. Equivalently, expand the finitely many possible color lists by cases, using as many existential variables as the largest list of required block positions and ignoring unused ones. This preserves the $\forall^*\exists^*$ prefix class. A conjunction of such sentences is equivalent to one such prenex sentence by renaming variables and bringing the universal blocks out first. If empty structures are allowed, keep an additional nonemptiness conjunct; this leaves the one-alternation bound along branches unchanged.

The resulting sentence is computable from $M$. The hierarchy alphabet is fixed independently of $M$; the extra finite signals and rule table can be enumerated from its transition table. The asserted uniqueness, nonexistence of finite models in the nonhalting case, and graph properties now follow. At the halting time $t$ the unique model contains at least $N^{2b}$ cells' worth of vertices, with $2^{b-1}>t$, so its order exceeds $t$.

## 5. Consequence for succinctness

Let $\mathcal C$ be the class of connected asymmetric bipartite planar graphs of maximum degree at most three. At any realized order $n$ let $s(n;\mathcal C)$ be the minimum length of a defining sentence for a member of $\mathcal C$ on $n$ vertices; take $q(n;\mathcal C)$ analogously for quantifier depth. The competitors in these definitions need not be in $\mathcal C$. We may even restrict the sentences in the minima to the prefix class just constructed.

Suppose $n\le f(s(n;\mathcal C))$ for some total recursive $f$. On input $M$ construct $\Phi_M$, of length $\ell_M$, and compute $\max_{0\le j\le\ell_M} f(j)$. Whenever $M$ halts this would bound its running time, by the theorem. Such a bound would decide blank-input halting, a contradiction. Exactly the same argument works for depth, or for any weaker restriction on graph class or defining syntax containing our examples. In particular it applies to the two classes singled out in Problem 5 and to their intersection. $\square$

## References

* O. Pikhurko, J. Spencer and O. Verbitsky, [*Succinct definitions in the first order theory of graphs*](https://doi.org/10.1016/j.apal.2005.04.003), Annals of Pure and Applied Logic **139** (2006), 74–109. See [Theorem 4.2 and the Simulation Lemma](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=12) and [§11, Problem 5](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=35), also in the [2004 preprint](https://arxiv.org/pdf/math/0401307#page=39).
* B. Durand, A. Romashchenko and A. Shen, [*Fixed-point tile sets and their applications*](https://www.sciencedirect.com/science/article/pii/S0022000011001358), Journal of Computer and System Sciences **78** (2012), 731–764. See [the macro-tile and fixed-point construction](https://arxiv.org/pdf/0910.2415#page=5). The verifier technique is theirs; the terminal boundary convention and the disjoint computation grids above are specified here to give the unique-model conclusion.
