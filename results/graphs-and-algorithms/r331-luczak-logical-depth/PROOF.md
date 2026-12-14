# The logical depth of a graph is not computable

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

In 2003 Tomasz Łuczak asked whether the minimum quantifier depth defining a given finite graph is computable. See [Pikhurko, Veith and Verbitsky, §10, Problem 2](https://arxiv.org/pdf/math/0311041#page=49) and the [historical attribution in Pikhurko and Verbitsky, §8](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=47). There are two versions depending on which graphs are allowed as competitors. They have opposite computability-theoretic behavior, and neither is decidable.

Use the first-order language of simple graphs with equality and adjacency, without colors, order or counting. For a finite graph $G$, write $D_{\rm all}(G)$ for the least quantifier depth of a sentence true of $G$ and false of every graph, finite or infinite, not isomorphic to $G$. Write $D_{\rm fin}(G)$ when only finite competitors are considered. Put a superscript $(a)$ on either parameter to restrict the defining sentences to at most $a$ quantifier alternations along any branch in negation normal form. No prenex restriction is made.

**Theorem.** Under computable many-one reductions,
$$
 \begin{array}{c|c}
 \text{threshold problem on inputs }(G,k)&\text{complexity}\\ \hline
 D_{\rm all}(G)\le k&\Sigma^0_1\text{-complete}\\
 D_{\rm fin}(G)\le k&\Pi^0_1\text{-complete}.
 \end{array}
$$
This holds unchanged for every fixed alternation allowance $a\ge1$. The hard instances $G$ can be taken **connected, asymmetric and of maximum degree at most three**. The competitors in the definitions are not required to be connected.

Moreover, for every sufficiently large integer $k$ there is such a $G$ with
$$
 D_{\rm fin}^{(1)}(G)\le \lceil\log_2 k\rceil+O(1)
 \quad\text{but}\quad D_{\rm all}(G)>k.
 \tag{1}
$$
In particular the distinction asked about in [Pikhurko, Spencer and Verbitsky, §11, Problem 1](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=34) is strict. We also obtain a nonapproximation consequence below. We do not address the separate question about the minimum number of variables.

The idea is to force a given finite collection of marked boxes with very shallow formulas, yet make it impossible for a much deeper formula to notice the addition of a tiled space without boundary. The boxes contain every large legal square patch, repeated through a third coordinate. Thus arbitrary, not necessarily deterministic, tile systems work: the bottom face fixes the contents of the box. Extra pieces must be boundaryless and therefore yield tilings. Short descriptions of very many individual boundary marks, and their absence deep inside the boxes, are both essential.

## 1. The source problems and the reduction

A domino system consists of a finite set $T$ of tile types and two allowed-neighbor relations on $T$, for the positive horizontal and vertical steps respectively. Consider the properties

* **Tile:** there is a legal tiling of $\mathbb Z^2$;
* **Per:** there is one with a positive horizontal and a positive vertical period.

Tile is $\Pi^0_1$-complete and Per is $\Sigma^0_1$-complete. Also Per and the complement of Tile are recursively inseparable. These are the classical domino results of Berger and Gurevich–Koryakov; see [Otto, Theorem 3.5](https://www2.mathematik.tu-darmstadt.de/~otto/papers/bisimP.pdf#page=23) and [Kuusisto, Meyers and Virtema, Theorems 2.2 and 2.4](https://lmcs.episciences.org/728/pdf#page=7). For the equivalent quadrant version, a quadrant tiling provides legal squares of all sizes and hence a plane tiling by compactness, or by passing to a nested sequence of centered squares. Eventual coordinate periods on the quadrant yield a periodically tiled rectangle in the tail that repeats on the plane. Conversely the plane tilings restrict to the quadrant.

We construct, effectively from the system and any sufficiently large $k$, a graph $G=G(T,k)$ with the following implications. The constant $C_T$ and a sufficient threshold for $k$ are computable from the domino system. Put $d_T(k)=C_T+\lceil\log_2 k\rceil$.
$$
\begin{aligned}
 \neg{\rm Tile}&\ \Longrightarrow\ D_{\rm all}^{(1)}(G)\le d_T(k),\\
 \neg{\rm Per}&\ \Longrightarrow\ D_{\rm fin}^{(1)}(G)\le d_T(k),\\
 {\rm Tile}&\ \Longrightarrow\ D_{\rm all}(G)> k,\\
 {\rm Per}&\ \Longrightarrow\ D_{\rm fin}(G)> k .
\end{aligned}
\tag{2}
$$
We take $d_T(k)\le k$. The upper bounds are proved by explicitly axiomatizing a structure and the lower bounds by ordinary, unrestricted Ehrenfeucht–Fraïssé games.

## 2. Marked boxes

Let $r_0=0$ and $r_{j+1}=3r_j+1$. Put
$$
 L=2r_k+3=3^k+2,\qquad h=4k.
$$
For each legal $L$-by-$L$ square patch take $k+1$ copies of the following box. Its cells are $(x,y,z)$ with $0\le x,y,z<L$. Directed edges $X,Y,Z$ are the respective positive unit steps where defined. The tile at $(x,y,z)$ is the patch tile at $(x,y)$, independent of $z$. If there are no legal patches, neither Tile nor Per holds and we output the one-vertex graph instead, for which the upper bounds are immediate.

Mark every boundary cell, meaning one with some coordinate $0$ or $L-1$. Use a different mark for each such cell in the **entire** collection of boxes. A mark consists of a link $J$ from the cell to the root of a full ordered binary tree of height $h$. Its two child relations are $P_0,P_1$. Each leaf carries a bit, so a mark can specify any binary string on $\{0,1\}^h$. There are $2^{2^h}$ possible marks. If $s=\max(1,|T|)$, the number needed is at most
$$
 (k+1)L^3s^{L^2}.
$$
The base-two logarithm of this bound is $O_T(9^k)$ whereas $2^h=16^k$. Use sufficiently large $k$ and assign strings injectively, for example in lexicographic order.

Finally enumerate the boxes in any order and use a relation $W$ joining their $(0,0,0)$ corners in one directed path. This makes the structure connected. All $W$-endpoints are boundary cells. Call the resulting structure $A$. Its signature consists of seven binary relations
$$
 X,Y,Z,J,P_0,P_1,W
$$
and a finite partition into unary colors: the cell colors indexed by $T$, an internal tree-node color and two leaf colors. Each binary relation is a loopless partial bijection, meaning at most one incoming and at most one outgoing edge at every element. Distances in this structure are in the undirected graph given by the union of the seven relations with orientations forgotten.

## 3. Shallow rules for the marks

Here and in Section 4 we construct a sentence $\Phi$ over this signature. Its depth will be $\lceil\log_2 h\rceil+O(1)$ and its branchwise alternation number at most one. Finite lists of tests are conjunctions or disjunctions; their lengths need not be small.

For a nonempty binary word $w$, let $P_w(u,v)$ say that the prescribed succession of child steps leads from $u$ to $v$. Define this by splitting $w$ into halves $w_1,w_2$ with lengths differing by at most one, and using
$$
 \exists t\,\bigl(P_{w_1}(u,t)\land P_{w_2}(t,v)\bigr)
$$
when $|w|\ge2$. Use a child atom at length one and equality for the empty word. This is purely existential of depth at most $\lceil\log_2 |w|\rceil$ for $w\ne\emptyset$.

Impose the color partition and partial bijection and typing rules. Require the child relations to have jointly at most one parent edge per target, including the exclusion of two labels from the same parent to the same target. A root is the target of a $J$-link from a cell. It must have no parent edge. Internal nodes have both children; leaves have no children. Require all nodes to be reached from a root by some word of length at most $h$. Require that every word of length below $h$ from a root, when realized, ends at an internal node, and every word of length $h$ ends at a leaf. More explicitly the coverage test on a tree node $v$ is
$$
 \exists x\,\exists u\,
 \left(J(x,u)\land\bigvee_{|w|\le h}P_w(u,v)\right),
$$
and the depth-specific tests use antecedents $J(x,u)\land P_w(u,v)$ with universally quantified endpoints. These conditions give disjoint full trees of height $h$: paths cannot merge by uniqueness of the parent edge, and roots cannot have a predecessor. The coverage test excludes detached tree components, including infinite ones.

If $\sigma$ is an assigned string, use the test
$$
 M_\sigma(x):=\exists u\,
 \left(J(x,u)\land
 \bigwedge_{w\in\{0,1\}^h}\exists v\,
 \bigl(P_w(u,v)\land {\rm Leaf}_{\sigma(w)}(v)\bigr)\right).
 \tag{3}
$$
This is purely existential. Require each assigned mark to be realized exactly once and every $J$-source to have one of the assigned marks. For example uniqueness uses
$\forall x\,\forall y\,(\neg M_\sigma(x)\lor\neg M_\sigma(y)\lor x=y)$.
The trees force distinct strings to be incompatible. All mark axioms have at most one alternation: positive path tests occur under universal guards or in existential assertions; negative ones in the antecedents of universal rules expand only to universals. There is no common prefix naming the marks.

## 4. Forcing the boxes and excluding unwanted components

An oriented direction is any of $X,Y,Z$ or their reverses, written as binary atoms with the arguments in the appropriate order. Use the following additional rules in $\Phi$.

1. For directions $B,C$ on different axes, along a $C$-edge the existence of a $B$-step is unchanged. Whenever both steps exist at a point they complete a commuting square. These are universal-existential rules on edges. For example $C(u,v)\land B(u,w)$ implies $\exists t\,(B(v,t)\land C(w,t))$; also use the reverse directions. Require the tile-neighbor conditions on $X,Y$, and identical tiles along $Z$.
2. A cell has a mark exactly when some oriented step is missing. To express this, require at every cell either a $J$-link or the existence of all six steps. Universally forbid a $J$-link together with witnesses to all six steps.
3. For each marked point require its specified tile and the specified presence or absence of each oriented step. Require each prescribed directed edge between marked cells, including all boundary face edges. For instance for an edge from label $\sigma$ to label $\tau$ use
$$
 \forall u\,\forall v\,(\neg M_\sigma(u)\lor\neg M_\tau(v)\lor X(u,v)).
$$
Require the prescribed $W$-links, and allow no others: under $\forall u\,\forall v$, an edge $W(u,v)$ must have a pair of labels from the prescribed list, expressed by a disjunction of conjunctions of positive label tests. An empty list forbids all such links.

All uses of a label are positive existential tests or their universal negations, with only universal guards except when asserting realization. Thus the alternation and depth bounds of Section 3 hold for all of $\Phi$. The actual structure $A$ satisfies $\Phi$.

**Reconstruction.** In any model, all marked cells are individually fixed. In each box its prescribed bottom face $z=0$ is present with the entire $X,Y$ grid, since all its points are marked. They are distinct in that box and across boxes. Starting at the marked corner of this face, its prescribed vertical wall edge takes the corner to the next level. Existence of a $Z$-step propagates to the whole connected horizontal face by rule 1. Commuting squares give all horizontal edges at the next level, and the $X,Y$ step-presence patterns propagate as well. The next corner is the prescribed one. Continue until the marked corner at level $L-1$ lacks a $Z$-step; then the whole final face lacks that step.

At each level the points are distinct by injectivity of $Z$. There are no collisions between levels or with other boxes: each constructed point has a unique $Z$-predecessor chain back to a bottom point, with no predecessor there. Its length determines the level and its endpoint determines the box and the two horizontal coordinates. Every other marked wall point coincides with the prescribed one by its vertical sequence of required wall edges from the bottom. The whole top face likewise agrees by the required horizontal edges from its corner. Thus all assigned marks are used. The bottom tile values propagate along $Z$. At each constructed cell every allowed direction has already been filled or is known to be absent, by the bottom and wall data and propagation, so no additional grid edges can touch these boxes. The $W$-path and mark trees are also fully determined. In particular $A$ is rigid, since even the ordered tree positions are fixed.

The only possible remainder consists of unmarked cells, with no links to the forced part. On it $X,Y,Z$ are total bijections with commuting steps. If it is nonempty, choose a cell $v$ and pull the tile labels back along
$$
 (i,j)\longmapsto X^iY^j(v),\qquad (i,j)\in\mathbb Z^2.
$$
This is a legal plane tiling. If the remainder is finite, the orders of the two permutations give horizontal and vertical periods. Hence in the absence of Tile the structure $A$ is uniquely defined even among infinite models. In the absence of Per it is uniquely defined among finite models. The construction uses the third coordinate specifically to force all interior tile values without a determinism assumption on the tile set.

## 5. Hiding an extra component

Suppose first that Tile holds. Let $U$ be the space $\mathbb Z^3$ with its three directed positive steps, colored by a plane tiling independently of the third coordinate. It has no tree nodes, marks or $W$-edges. If Per holds, we can instead use a finite rectangular three-torus, with horizontal sizes multiples of the corresponding periods, and all three sizes greater than $2r_k+1$. Every radius-$r_k$ ball there agrees with the corresponding ball in the lifted tiled space, including induced edges.

We claim that $A$ and $A\sqcup U$ agree up to quantifier depth $k$. Each radius-$r_k$ neighborhood in $U$ occurs at the central cell of each of the $k+1$ boxes for a suitable square patch, by taking the centered $L$-by-$L$ patch of its plane tiling. The central cell is at distance $r_k+1$ from the boundary, so none of the marks or connecting edges is seen. These $k+1$ centers are far apart even with the boxes linked: going from one box to another must leave and enter through the boundary. Their pairwise distances are at least $2(r_k+1)+1$.

Here are details of the game; in particular, rare boundary neighborhoods cause no difficulty. With $j$ rounds left maintain an isomorphism between the induced unions of radius-$r_j$ balls about the chosen elements, pairing the chosen elements. This starts empty. For the next round write $r=r_{j-1}$, so $r_j=3r+1$. If Spoiler plays within distance $2r+1$ of a previously chosen element, its whole radius-$r$ ball is inside the old union and Duplicator uses the existing isomorphism. All relevant distance tests and balls are preserved, since the paths demonstrating them stay within those old balls.

Otherwise use an element on the other side of the same rooted radius-$r$ ball type and at distance greater than $2r+1$ from all earlier choices. To see it exists, the forbidden regions within distance $2r+1$ of the earlier choices are matched by the old isomorphism, including the radius-$r$ ball types of every element there. If the requested type does not occur in $U$, its total counts in the two structures are equal and finite, so the counts outside the forbidden regions are equal too. If it does occur in $U$, both structures have the $k+1$ centers above with this type. Their separation is greater than $2(2r+1)$ because $r_k\ge 3r+1$. Each earlier choice therefore forbids at most one center. Either way a fresh matching ball exists. These new balls are disjoint from the retained radius-$r$ balls and have no edges to them, so the isomorphisms combine.

At zero rounds the chosen elements form a partial isomorphism, which gives the claim by the Ehrenfeucht–Fraïssé criterion, equally for an infinite second structure. The two structures are not isomorphic since $A$ is finite and $U$ is nonempty.

## 6. Simple graphs of degree at most three

We need an encoding with three features: the shallow rules must still have depth $\lceil\log_2 h\rceil+O_T(1)$ and only one alternation, while a game move must still cost just one move for the lower bound. We give the encoding explicitly.

Number the unary colors $1,\ldots,b$. For each element of color $c$ make a block as follows.

* Start with a cycle of length 20 with positions $0,\ldots,19$ in order. Positions $0,1,2,4$ have no attachments. At each other position attach one path starting there, with new vertices disjoint from all other paths.
* At positions $3,5$ use lengths $c$ and $b+1-c$ respectively. At the fourteen positions $6,\ldots,19$ use length 20, and assign their terminal vertices as the seven outgoing and seven incoming ports in a fixed order.
* For every binary edge $S(x,y)$ join the outgoing $S$-port of $x$ to the incoming $S$-port of $y$. This is an edge between distinct blocks, since the relations are loopless.

The result is a simple graph of maximum degree three. Its blocks are connected; if the structure is connected, so is the graph. Every port is used at most once.

For each color use the quantifier-free **ordered induced diagram** of its block, listing all vertices in the specified positional order. In an encoded graph its occurrences are precisely the actual ordered blocks of that color. Indeed the only 20-cycles are the core cycles. A cycle using an interblock edge has to traverse a length-20 port path to return to a core, and cannot have length 20; the remaining attachments alone do not form cycles. In a proposed diagram the sixteen core positions with attachments must map to the sixteen actual degree-three core vertices. The pattern of the remaining four vertices determines the cyclic labeling uniquely: the run of three unattached vertices and the asymmetric placement of the isolated fourth allow no nonidentity rotation or reflection. All paths are then forced from their starting positions, since each step after leaving the core has at most one continuation. A proposed color $c'$ must satisfy both $c'\le c$ and $b+1-c'\le b+1-c$ by the two color paths. Thus $c'=c$, and the port paths have their prescribed lengths. This proves the claimed recognition even though the diagrams themselves make no tests outside their tuples.

Require in a graph that every vertex belongs to such a diagram, that any two occurrences intersecting in a vertex are identical as ordered blocks of the same color, and that edges across different blocks are allowed only between the specified corresponding outgoing and incoming ports, at most one per port. These are universal-existential or universal conditions: coverage guesses a block around a given vertex; the other checks are universal on block tuples. They force exactly encodings of structures with the stated colors and partial bijections. The center representing an element is position 0. Isomorphisms induce isomorphisms of the decoded structures and the ordered blocks are rigid. In particular the encoding $G$ of $A$ is connected and asymmetric.

On legal encodings, the predicate of being a center, and its negation, have existential definitions by guessing a diagram and the relevant position. Color tests and their negations have such definitions on centers. For either sign of a binary relation on two centers, guess their diagrams and check the corresponding port edge or nonedge. This also works for coincident centers, since an induced block has no such edge. Negating the definition of the opposite sign gives **universal** definitions as well. All these definitions have bounded depth depending effectively only on the signature.

Relativize the quantifiers of $\Phi$ to centers. In negation normal form, use the existential or universal version of each literal, including the center guards, to match the last quantifier on its branch. Thus no extra alternation is required. Conjoin the block legality conditions separately. This translates $\Phi$ at an additive cost bounded by a computable constant depending just on $T$, giving the upper implications in (2). Concretely, the path predicates have depth at most $\lceil\log_2 h\rceil$; outside these predicates the tree, label and box rules above use only a bounded number of further nested quantifiers. One can take $C_T$ by adding 20 to the maximum depth of the finitely many block legality and literal formulas (including the color and center formulas), since $h=4k$ and the displayed rules use fewer than 18 nested quantifiers outside the path predicates. Choosing $k$ so that the mark count fits and $C_T+\lceil\log_2 k\rceil\le k$ is effective.

Conversely, an ordinary $k$-round strategy on the structures gives one on their graphs. For a play at any vertex of a block, play the underlying element in the structure game and answer at the same position in the corresponding block. Colors, coincidences and directed edges determine all necessary information. In particular a move on a port does not require simultaneously playing the other end of its external edge. Applying Section 5 to the encodings of $A$ and $A\sqcup U$ gives the lower implications in (2), even for unrestricted sentences. The competitor is finite whenever we used a torus.

## 7. Completeness, separation and approximation

The reductions in (2) give the hardness assertions: a yes answer for the all-model threshold is equivalent to failure of Tile, and for the finite-model threshold to failure of Per. This applies both without an alternation bound and for any fixed bound at least one.

For the all-model upper classification, enumerate eligible sentences and proofs of their equivalence, over simple graphs, to a full diagram sentence describing $G$ up to isomorphism with no extra vertices. Completeness of first-order logic makes this a semidecision procedure. For the finite-model classification there is an effective finite list of candidate forms at depth $k$. Rename bound variables by depth. Recursively construct representatives as positive Boolean combinations of literals and one-quantifier extensions of representatives from the next depth, limiting the allowed quantifier kind by the branch's last quantifier and remaining alternation budget when applicable. At each stage disjunctions of conjunctions of subsets of the finitely many available constituents suffice. This preserves the depth and budget. For every candidate true on $G$, search for a finite nonisomorphic counterexample to its defining $G$, that is, another finite graph satisfying it. Finding one for each such candidate semidecides failure of the threshold. This proves the two asserted completeness classifications.

Some system tiles the plane but has no periodic tiling, since otherwise the two undecidable properties Tile and Per would coincide and be both recursively enumerable and co-recursively enumerable. Fixing such a system in (2) proves (1).

Finally for either parameter $D_\bullet$ in the theorem, with any of the stated alternation conventions, there is no computable upper estimate $B(G)$ satisfying
$$
 D_\bullet(G)\le B(G)\le g(D_\bullet(G))
$$
for a nondecreasing computable function $g$ with $g(d)=2^{o(d)}$, even on the indicated hard class of inputs. Otherwise for each system search for a sufficiently large $k$ satisfying the construction inequalities and $g(d_T(k))<k$. The search terminates because $d_T(k)=\lceil\log_2 k\rceil+C_T$. Testing whether $B(G(T,k))<k$ would separate systems not tiling the plane from periodically tiling systems, contrary to recursive inseparability. In particular even a polynomial in the true depth is impossible as a uniform guarantee on a computable upper bound. $\square$

## References

* O. Pikhurko, H. Veith and O. Verbitsky, [*The first order definability of graphs: Upper bounds for quantifier ranks*](https://arxiv.org/abs/math/0311041), 2003, [§10, Problem 2](https://arxiv.org/pdf/math/0311041#page=49).
* O. Pikhurko, J. Spencer and O. Verbitsky, [*Succinct definitions in the first order theory of graphs*](https://doi.org/10.1016/j.apal.2005.04.003), Annals of Pure and Applied Logic **139** (2006), 74–109, [§11, Problems 1 and 6](https://pikhurko.github.io/E/PikhurkoSpencerVerbitsky06apal.pdf#page=34); [2004 preprint](https://arxiv.org/pdf/math/0401307#page=39).
* O. Pikhurko and O. Verbitsky, [*Logical complexity of graphs: a survey*](https://arxiv.org/abs/1003.4865), Contemporary Mathematics **558** (2011), 129–180, [§8](https://pikhurko.github.io/E/PikhurkoVerbitsky11cm.pdf#page=47).
* M. Otto, [*Bisimulation-invariant Ptime and higher-dimensional μ-calculus*, Theorem 3.5](https://www2.mathematik.tu-darmstadt.de/~otto/papers/bisimP.pdf#page=23), for the classical domino theorems including inseparability.
* A. Kuusisto, J. Meyers and J. Virtema, [*Undecidable first-order theories of affine geometries*, Theorems 2.2 and 2.4](https://lmcs.episciences.org/728/pdf#page=7), for the two completeness statements.
