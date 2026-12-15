# Exact first-order spectra with planarity forced: higher-memory simulations

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Dawar and Kopczyński, [*Bounded degree and planar spectra*, §8, last question](https://arxiv.org/pdf/1609.01789#page=20), ask whether one can simulate machines with higher memory requirements when the defining sentence itself must enforce planarity. Their [Theorem 7.1](https://arxiv.org/pdf/1609.01789#page=18) uses logarithmic space and time $N^{1-\epsilon}$. We give forced-planarity simulations for **both** of the time and space bounds in their [Theorems 6.1 and 6.2](https://arxiv.org/pdf/1609.01789#page=15), where they instead restricted the eligible models to planar ones.

Here a spectrum concerns finite models; every requirement on models below is a requirement on **all finite models**, without any planarity filter. The input to a machine is the binary representation of the integer $N$, not a word of length $N$. Use the notation of [Dawar and Kopczyński, §2](https://arxiv.org/pdf/1609.01789#page=4):

* $\mathrm{NTS}_2(N)$ consists of sets accepted by nondeterministic multitape Turing machines with time and space bounds whose product is $O(N)$.
* $\mathrm{NTIME}_2^{S}(N/\log N)$ uses nondeterministic machines with two stacks running in time $O(N/\log N)$. There is no additional space bound.
* $\mathrm{FPPifSpec}_2$ uses first-order sentences with two partial injective functions and unary predicates, with all models planar.

**Theorem.** Every set in
$$
 \mathrm{NTS}_2(N)\ \cup\ \mathrm{NTIME}_2^{S}(N/\log N)
 \tag{1}
$$
is the spectrum of a first-order sentence using **only adjacency and equality** whose finite models are connected bipartite planar simple graphs of maximum degree at most three, asymmetric at all sufficiently large orders. In particular
$$
 \mathrm{NTS}_2(N)\ \cup\ \mathrm{NTIME}_2^{S}(N/\log N)
 \ \subseteq\ \mathrm{FPPifSpec}_2 .
$$
The inclusion uses $\mathrm{FPPifSpec}_2$ in the finite-structure sense. The definition in [§2, p. 4](https://arxiv.org/pdf/1609.01789#page=4) says “all models”; the finite reading is also indicated by [Theorem 3.1, p. 5](https://arxiv.org/pdf/1609.01789#page=5), whose assertion that all successor reducts have the indicated finite form, despite unbounded finite model sizes, could not hold for arbitrary infinite models by compactness. No conclusion about planarity of infinite models is claimed here.

There is no rescaling of the input integer or of the spectrum. We use positive orders; the empty model, if included in the convention, can be treated separately. This answers the higher-memory simulation question, not the broader question of exact complexity characterization. No strict separation of machine classes is asserted.

## Outline

We use a rectangular clock. Two ordinary binary counters exclude finite cylinders, and an arithmetic tile rule excludes periodic components having no boundary. The clock carries either the complete space-time tableau of the multitape computation or just a narrow controller with the stack actions on its two sides. In the second case the side arcs are not assumed planar. They are forced to be nested or disjoint by a local check of the entry and exit visits of parse trees.

To control size we group $K$ consecutive rows and columns at once, where $K$ is a large **constant**. The resulting block needs only $O(K)$ bits of interface, not $K^2$ bits of tableau. It is encoded by a graph of $q=O(K)$ vertices, or $q+1$ for an independently marked block. The clock computes the exact number of graph vertices from its dimensions, $q$ and the marking. Packing gives the necessary constant-factor savings even with an uncolored graph vocabulary.

## 1. The clock and exclusion of extra components

First describe a board of physical blocks with east and north partial bijections $X,Y$. The term *partial bijection* here means a bijection from a subset to a subset. Use west and south for the inverses. The two shifts must be loopless. In all four choices of signs for the two axes require:

* along a step in one axis, availability of a given step in the other axis is unchanged;
* if both transverse steps are possible at a point then their two composites exist and agree.

Require exactly one point where west and south are both absent. These are first-order conditions.

For a point $v$, let $I,J$ be the integer intervals of allowed signed numbers of steps from $v$ along the two axes. Then
$$
 (i,j)\longmapsto X^iY^j(v)
 \tag{2}
$$
is a surjection from $I\times J$ to its shift-component, with all step directions and absences preserved. Indeed, a walk in one axis can be transported past one transverse step by successive squares, preserving also the absence of a possible next step. Iterating and cancelling inverse steps gives (2) and shows its image is closed under all steps. If both intervals are finite, predecessor distances recover the two coordinates, so the component is an actual rectangle. In a finite component an infinite interval means a cycle of the corresponding partial bijection, hence a positive period of the whole lifted array along that axis by commutation. The interval is then doubly infinite.

There are two local tests excluding these periodic possibilities.

**One periodic axis.** Each physical block represents a $K$-by-$K$ patch of logical cells. The implementation using just the interface of the patch is given in Section 5. On a board of finite width $W$, put a nonwrapping binary counter of $KW$ bits along the rows, increasing by one per physical row from south to north. Use the low end at the west boundary, and forbid carry out at the east boundary. More precisely, start at zero at a south boundary, add one on the first logical row of each physical row and copy on the other logical rows. If there is no south boundary, still impose these transition rules. They are local, using a carry from each bit to the next within a row and a copy of the preceding row's output as input. This excludes every positive vertical period when the width is finite. Use the transposed rule as well. A genuine $W$-by-$H$ rectangle passes these tests provided
$$
 H<2^{KW},\qquad W<2^{KH}.
 \tag{3}
$$

**Two periodic axes.** We use the row-multiplier idea of [Kari](https://vpoupet.github.io/coursM2/td/ref/kari96.pdf). On the physical blocks use digits $z\in\{1,\ldots,6\}$. In each row with a north neighbor choose one pair $(P,Q)$ from $(2,1),(1,3)$, constant along the row. For each block with northern digit $z'$ require
$$
 Pz-Qz'=c_{\rm right}-c_{\rm left},
$$
where the carries are integers between $-3$ and $3$ and must agree on every common side along the row. At a missing side the inside carry is unrestricted within this range. On a horizontally periodic lift, summing over a period shows that the positive row sum is multiplied by $2$ or divided by $3$ at every step north. No positive vertical period is then possible.

This test allows every finite rectangle. Starting at $a_0=1$, take $a_{j+1}=2a_j$ if $a_j\le3$ and $a_j/3$ otherwise, so $1\le a_j\le6$. Use row digits $\lfloor(i+1)a_j\rfloor-\lfloor ia_j\rfloor$ at column $i$, and use $P\lfloor ia_j\rfloor-Q\lfloor ia_{j+1}\rfloor$ for the left carry. Since $Pa_j=Qa_{j+1}$ these carries are in range and the rule holds.

Thus in a finite model every shift-component is a finite rectangle. The unique southwest corner forces a **single** rectangle. This reasoning ignores additional edges implementing the stacks; they cannot excuse any failed shift test. In particular no disconnected toroidal clock can absorb an arbitrary number of surplus vertices.

## 2. Two stacks by noncrossing side links

Write $U=KW$ and $V=KH$ for the numbers of logical columns and rows. Each logical row has one action on each stack: push a specified symbol, pop a specified symbol, or do nothing. Tests and simultaneous operations can be decomposed into a constant number of steps of this kind. Empty-stack tests can use a special bottom symbol pushed at initialization. A top test can pop the claimed symbol and restore it. Require that both stacks start and end empty; after acceptance the machine may empty them by a cleanup phase ending with removal of the bottom symbols. Padding rows use the neutral action. The start, cleanup and symbol rules are enforced by the controller; a claimed pop must actually be legal.

The following encoding of a stack transcript will be used separately on the west and east sides. It has a bounded number of token positions per logical row and a single matching link per token. No transitive closure or built-in linear order is needed to verify it.

A nonempty balanced word with neutral letters is described by these ordered tree nodes:

1. A neutral leaf emits one neutral letter.
2. A bracket node emits a push on entry and the matching pop on exit, and has zero or one child describing its interior.
3. A concatenation node has two ordered children and emits no letters.

Every node has one entry and one exit token, in depth-first order, **including** the neutral leaf whose two tokens are consecutive. The neutral letter is emitted on entry. Every nonempty legal transcript has such a tree: split into its sequence of top-level neutral letters and matched bracket pairs with their interiors, group the sequence by binary concatenations, and recurse inside pairs. Conversely all these trees give legal transcripts by induction.

**Bounded spacing.** When grouping a sequence of items by binary concatenations, alternately split off the first item, then the last of the remainder, then the first of the new remainder, and so on. The internal concatenation nodes form a single descending chain alternately taking the right and left child. In the depth-first visit list, a run of concatenation entries has at most two members, since consecutive such entries descend through first children. Likewise a run of exits has at most two members, ascending from last children. A gap with no emitted letter can have a neutral leaf's exit, concatenation exits, and concatenation entries, in that order, but cannot go past a bracket entry or exit or a neutral entry. Thus there are at most five silent tokens between letters, with the same bound before the first and after the last. Assign an initial silent prefix to the first row and all other silent tokens to the preceding letter's row. For example $D=12$ ordered slots per row suffice. Require the used slots of each row to form a nonempty prefix with exactly one emitting token and the prescribed letter. Adjacency of consecutive tokens now means either consecutive used slots in one row or last to first across consecutive rows. It is a fixed local test.

**Checking the tree.** Require a bijective matching of entry to exit tokens of the same node type and symbol. Write $e(s)$ for the exit matched to an entry $s$, and $\nu$ for immediate successor in the token path, when defined. For each entry require the following equations, with all displayed successors defined and all indicated child starts entries:

* At a leaf or childless bracket, $\nu(s)=e(s)$.
* At a one-child bracket, $c=\nu(s)$ and $\nu(e(c))=e(s)$.
* At a concatenation, $c=\nu(s)$, $d=\nu(e(c))$ and $\nu(e(d))=e(s)$.

Declare the first token a root entry with exit the last token. The child occurrences specified in these tests must use the root zero times and each other entry exactly once. These conditions are first-order; they concern immediate successors, the matching edges and bounded-length compositions.

To check soundness, form the finite directed graph of entries, with the indicated child edges. Its underlying graph is connected: **every consecutive pair of tokens** belongs either to the same node, to a parent and child, or to two children of the same parent. Indeed each entry's outgoing successor is accounted for by its own test, and each nonfinal exit's outgoing successor by the test of its unique parent. All tokens form a single path since the clock is a single rectangle. The connected node graph has exactly one fewer edge than vertices by the incoming-occurrence requirements, so it is a tree, directed from the root. This rules out spurious finite cycles of visits, even ones that might have obeyed local matching tests in isolation. Inducting up that tree using the equations proves that each node occupies the contiguous interval from its entry to its exit, with the prescribed word. Thus the matching arcs on each side are nested or disjoint, without having assumed any embedding. The two stacks have disjoint slot lists and links are permitted only within their own side; one matching can be drawn in the west exterior half-plane and the other in the east exterior half-plane. No comparison of the two matchings or noninterleaving condition on the **combined** time order is needed.

## 3. Recovering the exact graph order

The graph encoding in Section 5 has a fixed number $q$ of vertices per physical block and one extra vertex for a marked block. Here $q=O(K)$, with the constant allowed to depend on the machine. The logical computation is given $q$ as input bits, not as a state of its alphabet. We describe all size checks before selecting $K,q$.

Use physical row types: a sequence of fully marked rows, one dividing row having a marked prefix of columns, and a sequence of unmarked rows. Either sequence may be empty; the prefix may be empty or full. Impose this by constant row types checked along horizontal edges and allowed consecutive types vertically (full to full or dividing, dividing to empty, empty to empty); impose full or dividing at the bottom, empty or dividing at the top. In the dividing row forbid a step from unmarked to marked. Copy a bit along each physical column indicating whether its dividing-row block is marked. Let $a$ be the number of full-type rows and $b$ the length of the marked prefix of the dividing row. The total graph order is
$$
 N=qWH+aW+b .
 \tag{4}
$$
The sentence must force the verifier input to be exactly this number.

In addition to the counters for $H$ and $W$ in Section 1, use two counters with the same layouts, incrementing only at a full-type row for $a$, or at a column with the copied bit for $b$. For clarity, $H,a$ are stored in horizontal words of $U$ bits at the top; $W,b$ are stored in vertical words of $V$ bits at the right. All counters start at zero on the appropriate initial side and cannot wrap. Values are read after the updates of the final row or column. These rules need only a fixed number of bit and carry tracks, with a prescribed input bit at a counter's low end. The first logical row or column of each block is known from the position in its $K$-by-$K$ patch, without a growing cell alphabet.

Copy the final horizontal words down each logical column to the bottom. Bring the two vertical words to the bottom by southwest diagonal copying. In coordinates starting at zero, bit $i$ from $(U-1,i)$ arrives at $(U-1-i,0)$ if $i<U$. Require each signal reaching the west edge **above** the bottom to be zero, so that no nonzero high bits can be lost when $V>U$. Unfed diagonal starts on the top have value zero. Thus when $U>V$ the two reversed words have the proper padding too. Diagonal tests have fixed radius. Write the binary digits of $q$ with zero padding along the bottom, prescribed at the first $K$ positions and zero thereafter; we will have $q<2^K$. These assignments supply the exact input tracks $W,H,a,b,q$ for the arithmetic check.

A fixed multitape controller reads the tracks, computes (4) and prepares the usual binary representation of $N$. It can do so in space $O(\log(N+2))$ beyond its input tracks and time $O(U+\log^2(N+2))$. For example, copy the two reversed tracks by scanning back from the right, copy the others forward, trim high zeros and use binary schoolbook arithmetic. Scanning the length-$U$ tracks, including any padding, takes $O(U)$ steps; one can scan first to locate each most significant bit and copy only significant bits (reversing the traversal if needed). All numbers used in (4) have $O(\log(N+2))$ significant bits. For soundness reject overflows or any attempt to leave the allotted columns. The arithmetic program does not contain $K$ or $q$ in its transition table.

The rest of the controller either simulates the multitape machine directly, or simulates the two-stack machine with the action tracks of Section 2. In the latter case the binary input can be put on the appropriate stack by a scan and pushes, or maintained on a read-only controller tape if the machine uses a separate input head. The initialization and final stack cleanup cost $O(\log(N+2)+t+1)$ steps for a $t$-step computation, since the total number of pushed symbols is bounded by that quantity. All controller rows not using a stack supply neutral actions. Acceptance is required by the last row, with a stationary accepting state for unused time.

We recall why these tableau constraints are local, including for a nondeterministic multitape machine. Give each tape its own symbol and head track across the logical row. Copy the control state, the symbols being read, and one selected transition as fields constant along that row. A cell with a head checks its claimed symbol; a cell sees from itself and horizontal neighbors the update to its symbol and the next head position. Require the prescribed initial row with one head per tape, the legal transition at each step and the corresponding control state on the next row. Boundary tests forbid head escape and give the appropriate left-end convention. Thus every row has one head per tape by induction. Copy each selected stack action to its emitting slot on the appropriate side. We can use one transition per row, requiring the last row to be stationary accepting and neutral; any fixed extra initialization or final rows are absorbed in the bounds. No constraints guess the input independently of (4). In particular a finite model yields a real accepting computation at its actual order, not at a nearby integer.

## 4. Required dimensions of the logical computation

Here we give the estimates independently of the choice of the packing constant. Put $\ell_N=\lceil\log_2(N+2)\rceil$. For every sufficiently large accepted input there is a number $s_N$ such that
$$
 \ell_N\le s_N\le C\sqrt N
 \tag{5}
$$
and, for fixed positive constants $A,B$ independent of $K,q$, logical dimensions satisfying
$$
 A s_N\le U\le 2A s_N,\qquad V\ge B N/s_N
 \tag{6}
$$
suffice for all the preceding checks and an accepting computation whenever the physical dimensions and marks give (4). We take $A,B$ large enough to hold the counter words and avoid all boundary overflows.

For the two-stack machine use $s_N=\ell_N$. The controller has only $O(\ell_N)$ space in addition to the given input tracks and the stacks, whose entire histories are certified on the sides. The $O(N/\ell_N)$ time allows the machine, loading, cleanup and all polynomial-in-$\ell_N$ overhead just described.

For the multitape case choose a shortest accepting computation, with $t$ transitions and $s$ visited work space. If the machine counts the input as space, include those cells as well. Then $t s=O(N)$ (using at least a constant for space). We may set $s_N=s+\ell_N$ up to fixed factors. Indeed $t(s+\ell_N)=O(N)$: if $s\ge c\ell_N$ this is immediate. Otherwise on a fixed input the number of possible configurations with at most $s$ work space is at most $\ell_N^{C_0}2^{C_0(s+1)}$ for a machine-dependent constant $C_0$, allowing a separate read-only input head. A shortest accepting computation has no repeated configuration. Choose $c$ small enough to get $t\le\sqrt N$ in this latter case for large $N$. Also $s=O(t+\ell_N)$ since the number of tapes is fixed and heads move a bounded distance per step. These bounds imply (5). They give sufficient room in (6) for the actual computation, including its initial input and the arithmetic overhead $O(U+\ell_N^2)$, because $s_N=O(\sqrt N)$. We use the usual bounded read-only input convention if such a tape is present.

These estimates concern existence on accepted inputs. The sentence need not compute $s_N$, a time bound or a space bound. On every input it verifies the actual computation written in the model. There is no acceptance by stopping early or running a guessed padding branch before acceptance.

## 5. Packing and the uncolored graph sentence

### The interface

Fix a sufficiently large integer $K$. At the physical level we need only a string of $O(K)$ bits per block, plus the four shift links and the matching links of Section 2. Here is why the implied constant can be fixed **before** choosing $K$.

All logical-cell tests in Sections 1–3 apart from the token matching tests are fixed-radius tests with a fixed finite cell alphabet. A bounded number of extra flags record a physical side, a first logical row or column of a block, a designated corner, or a bit of the prescribed binary input for $q$. Their values are prescribed by positions, marks, and the block's boundary flags. We do not store a $K$-valued coordinate or a $q$-valued state in every logical cell. The constant number of physical-level flags, multiplier digits and carries is harmless. There are also $D$ slots from a fixed alphabet per logical row on each of the two outer sides, including vacancy and node-type information.

Choose a fixed radius $r$ containing the local tests. For $K>2r$ retain the states on the inside border of thickness $r$ of each $K$-by-$K$ patch, as well as its physical data and slot strings. Use the fixed shifts to inspect the border data of the at most eight neighboring patches, including diagonals where present. Require by a finite table that the current patch have **some** filling agreeing with its border and satisfying all tests centered in it when those neighboring borders and missing sides are used. The table is obtained by finite enumeration, even when the fillings are nondeterministic. All tests centered in one patch that consult another use only that other's retained border. Hence local witnesses glue by choosing one filling independently in each patch. In the converse direction a genuine filling supplies the table entries. The token matching tests use the explicitly represented slots, their immediate successors and matching links, not any unrecorded interior data.

The retained border has at most $4rK$ cells and the side slots number at most $2DK$. In particular the number of bits is at most $c_0+c_1 K$ for fixed constants depending on the machine. The potentially much larger table affects sentence length, **not** vertices per block. Even the specified input word for $q$ uses just one fixed bit track with entries tested against position-dependent constants in the bottom-left patch.

### A constant-size unit

Use an ordered chain of $M=M(K)$ units for each block, with
$$
 M\ge \max\{c_0+c_1 K,\ 2DK+4+1\},\qquad M=O(K).
$$
Choose these lengths once for the encoding, padding unused bits by zero. A unit carries one bit and has room for one external port. Give each of the four shift ports and each potential east or west token slot its own unit; the extra unit reserved for the size mark has no used port. Run the chain in the cyclic order of these terminals on the boundary of a rectangular disk, cutting this order at an arbitrary fixed gap. On each outer side the slot order in the drawing is bottom to top in time and in within-row token order. Along a clockwise boundary traversal this means reversing one side's listing. The same layout is used in each block. A shift port is used only when that neighboring block exists; a token port only at an occupied slot on the appropriate outer side.

For a unit take a 10-cycle with cyclic positions $0,\ldots,9$. Leave positions $0,1,2,4$ bare. Attach disjoint paths of the following lengths, counted in new vertices:

* at $3,5$: lengths $1,2$ or $2,1$ according to the bit;
* at $6,7$: length $10$ each, the predecessor and successor paths;
* at $8,9$: lengths $10,11$ or $11,10$, the first being the external port path and the other a dead end.

The external path has length $10$ for an east or north shift, an entry token or an unused port, and $11$ for a west or south shift or an exit token. On the reserved unit only, the port is unused and the dead-end length is $11$ plus the mark bit. Thus a unit has $54$ vertices except for that one possible extra vertex. Put
$$
 q=54M.
 \tag{7}
$$
In particular $q=O(K)$ and $q<2^K$ for large $K$, as required in Section 3. No alphabet or width estimate used to choose $M$ depends on the numerical value of $q$.

Join consecutive units in the chain by a single edge from a successor terminal to the next predecessor terminal. Join used external terminals in pairs by single edges exactly for the shifts and matching links. Token links may join units of the same block, but always two different slots. All other terminals remain free. The mark bit is included in the recorded data and required to agree with the reserved dead-end length.

### First-order recovery and verification

For clarity, these instructions can be checked in plain graph first-order logic without guessing a partition into units or coloring the graph by second-order variables.

1. Find simple 10-cycles and require their core degree pattern to be exactly the indicated one (degrees two at the four bare positions and three elsewhere). This fixes the numbering: the unique run of three bare positions and the asymmetry of the fourth rule out every nonidentity dihedral symmetry. Require the prescribed six paths, following the unique neighbor outside the cycle at each attached position and continuing through degree-two interiors. The two short paths and the two chain paths have their lengths determined independently of the external port. Chain terminals may have one further edge, with the first predecessor and last successor free.
2. Use the chain-terminal adjacencies to require disjoint directed chains of exactly $M$ units, including a unique index and first unit for each unit. These are bounded first-order patterns, since $M$ is constant for the sentence. Read all bits along the chain by the short paths, reject invalid codes and thereby determine the roles and lengths of the two remaining paths in each unit. Require that every vertex has exactly one such unit and position in it, that unused terminals and dead ends have no further edge, and that the only further edges are the stated chain and used-port adjacencies. Each used terminal has exactly one further edge. Distinct unit positions and disjointness can be checked directly by equality tests on these bounded diagrams. All degree conditions and path lengths here are fixed first-order tests.
3. Interpret a block by position zero in its first unit, each data bit by its specified unit, and links by the relevant port adjacencies. Slots are fixed indices in the block, so quantification over slots is a finite disjunction or conjunction over indices and an ordinary block quantifier. Enforce all the preceding board and matching axioms, including the interface tables, by this interpretation. No extra relations occur in the resulting sentence.

In an intended graph the only 10-cycles are the unit cores: leaving a core on a path that can reach another unit already needs ten edges before the linking edge. The subgraph off the cores consists solely of paths, so there is no other cycle there. Consequently the recovery accepts every intended graph with its actual unit and chain structure. Conversely the tests demand that the recovered diagrams exhaust the graph with exactly the specified edges, so a finite model is an actual encoding. In particular (4) is exact. The shift rectangle is rigid relative to its directions because its coordinates are fixed by the corner. Every unit and then every vertex is fixed by the decoded positions, so the graph is asymmetric.

### Graph properties

Each graph is connected by the shift rectangle and internal chains and has maximum degree at most three. In each unit color the even cycle positions zero, the others one, extending alternately along the paths. The predecessor and successor terminals have opposite colors, as do the ends of every used external link by the choices of port length. This proves bipartiteness.

Each block fits in a disk with the prescribed terminal order. For instance draw the chain along an arc just inside its boundary, placing each unit in a smaller disk, with predecessor and successor at the two ends of its arc and the external port directed outwards. The three distinguished paths can be put in that cyclic order by the choice of orientation of the core in its disk; unused paths fit in adjacent sectors. Draw the four shift directions along the rectangular grid, placing each corresponding port on its own side. At an outer side there is no shift edge through that side, and the stack terminals occur there in their prescribed time order. By Section 2 the side links can be drawn without crossings in their own exterior half-planes, including when both endpoints are in the same block. In particular they never need to pass through the rectangle or each other. Every finite model is planar.

## 6. Choosing the constant and hitting every accepted order exactly

Choose $K$ sufficiently large and then $M,q$ as in Section 5. For a sufficiently large accepted order $N$ and the $s_N$ of Section 4, set
$$
 W=\left\lceil\frac{A s_N}{K}\right\rceil,\qquad
 H=\left\lfloor\frac{N}{qW}\right\rfloor,\qquad
 R=N-qWH .
$$
Then $A s_N\le KW\le 2A s_N$ for large $N$, and
$$
 KH\ge \frac{K^2}{2Aq}\frac{N}{s_N}-K .
$$
Since $q=O(K)$ with fixed implied constant, choose $K$ so the coefficient exceeds $2B$. Thus (6) holds for all sufficiently large $N$, with (3) and enough bits for every size check. Also $H\to\infty$ and in particular $H\ge q$. Write $R=aW+b$ with $0\le b<W$. Since $0\le R<qW$, we have $0\le a<q\le H$, so the mark pattern of Section 3 realizes exactly $R$ extra vertices.

The clock, the accepting computation and the two stack transcripts when needed all fit. The multiplier layer can always be filled, and the interface and graph construction therefore give a model of order precisely $N$. Conversely, any finite model of the simulation sentence gives a genuine accepting computation on its own order, by Sections 1–5. Finitely many small exceptions to the completeness construction can be handled by separate disjuncts giving individual paths of the accepted orders. This preserves the graph properties, with asymmetry asserted only at sufficiently large orders.

Finally, every finite simple graph of maximum degree at most three has its edges representable as the union of two directed partial bijections after forgetting directions. To see this, take two copies, and join corresponding vertices by enough parallel edges to make the multigraph 4-regular. Orient Euler tours of each component, giving indegree and outdegree two. Split each vertex into an outgoing and incoming copy; the resulting bipartite 2-regular multigraph decomposes into two perfect matchings by alternating on cycles. Each matching gives a partial bijection on restriction to the original graph edges in the first copy. Thus in a two-partial-injection vocabulary we can interpret adjacency by the symmetric union of the two relations, forbid loops and enforce the graph sentence on that union. Every encoded graph admits such an expansion of the same cardinality, and the Gaifman graph of every expansion is the same planar graph. This proves (1) with planarity forced. $\square$

## References

* A. Dawar and E. Kopczyński, [*Bounded degree and planar spectra*](https://lmcs.episciences.org/4050), Logical Methods in Computer Science **13**(4), 2017, [preprint](https://arxiv.org/abs/1609.01789). See §§2, 6–8, especially the last question in §8.
* J. Kari, [*A small aperiodic set of Wang tiles*](https://vpoupet.github.io/coursM2/td/ref/kari96.pdf), Discrete Mathematics **160** (1996), 259–264. The arithmetic row-multiplier method is used here solely to rule out doubly periodic clock components.
