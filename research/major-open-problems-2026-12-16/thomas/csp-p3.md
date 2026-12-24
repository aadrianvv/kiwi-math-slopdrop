# A CSP dichotomy for all reducts of the two circular digraphs and the twisted poset

**Theorem.** Let \(A\) be any finite-signature relational structure parameter-free first-order definable, on the same domain, in one of \(S(2), S(3), P(3)\) of Cherlin's classification. Then \(A\) pp-constructs \(K_3\) and its CSP is NP-complete, or \(\operatorname{CSP}(A)\) is in P. Neither the arrows nor the nonedges need be named; equalities, repeated entries and predicates of arbitrary fixed arities are allowed.

This is the decision/pp-construction dichotomy, not an effective algorithm classifying the input signature. It concerns three homogeneous oriented graphs, not all homogeneous digraphs. The named arrow problems are classical: see Bodirsky–Nešetřil, [*Constraint Satisfaction with Countable Homogeneous Templates*, Propositions 4 and 6 and the intervening discussion](https://iti.mff.cuni.cz/series/2005/244.pdf). In particular we use their adjacency gadget for \(P(3)\) explicitly below. The problem here is **all reducts**.

We use the [twisted-poset companion](thomas-p3.md) (the five-reduct proof) for its coordinate conventions, its Ramsey justification and the uniform-order argument in §5. We will not infer facts about endomorphisms from the closed-group classification.

## 1. Reductions and forward tables

A pp-construction of \(K_3\) means a graph on a fixed power of the template with primitive-positive adjacency and homomorphisms in both directions with \(K_3\); isolated unused vertices are harmless. It gives NP-hardness by expanding the fixed pp formulas. All CSPs here are in NP: guess a finite colored ordered or partially ordered chart, including the equality pattern, and check its diagram. Homogeneity in a finite relational language makes each fixed basic predicate a union of finitely many diagram types.

We will pass from \(A\) to its restriction to an induced copy of a simpler base when every finite substructure maps there homomorphically. The restriction is a first-order reduct of that base, since the finite diagram on each tuple determines the original predicates. These templates are homomorphically equivalent: the reverse map is inclusion, and the forward map exists by compactness, taking orbits of partial homomorphisms on the first \(n\) vertices under the oligomorphic target group. An infinite branch exists by finite branching, and representatives extend successively by postcomposition. The CSP and pp-constructibility pass along the equivalence (apply both homomorphisms coordinatewise to a pp power). It suffices that every finite tuple **can be moved by an endomorphism into a diagram realizable there**, because homogeneity then moves that image into the chosen copy.

We use the known pp-construction/P alternatives for finite-signature reducts of:
* the ordered rationals, by the temporal dichotomy [in the form of Theorem 45 here](https://arxiv.org/pdf/2409.07285#page=26);
* the generic poset, by [Kompatscher–Pham, §§8–9, in particular Theorems 67–68 and the proofs](https://arxiv.org/pdf/1603.00082#page=27);
* a finite unary partition, including pure equality, by [Bodirsky–Mottet, Theorem 6.1 and its proof](https://lmcs.episciences.org/4521/pdf#page=28).

For the last two references the hard alternative may be stated using a pp-interpretation with constants in the model-complete core, or a failure of pseudo-Siggers there: see also [Barto–Pinsker, Corollary 4.4](https://arxiv.org/pdf/1909.06201#page=15) and the finite core version. The uncolored order/poset algorithms and the unary algorithm are the positive alternatives, not an inference that NP-hardness by itself gives a pp-construction. In the poset case use the temporal or equality alternative after a chain or antichain reduction, and the actual pp-interpretations and algorithms in the remaining cases. For the parameter conversion, orbits of a model-complete core are pp-definable. Replace the parameters of a pp-interpretation by extra coordinates constrained to their orbit and required equal on the two ends of an interpreted edge. This gives disjoint copies up to the interpreted equivalence, which pp-construct the same graph. Return from the core by homomorphic equivalence.

Here is the orbit fact in the form needed. If every endomorphism of an oligomorphic structure agrees on each finite tuple with some automorphism, every tuple orbit is pp-definable. For a tuple outside the given orbit some finite positive atomic diagram about a representative of the orbit cannot map to it: otherwise use the same finitely branching argument, now over the fixed target tuple, to obtain an endomorphism. Project out the auxiliary variables and intersect the resulting pp tests for the finitely many other orbits. This also proves the stated fact for model-complete cores.

For a signed base diagram \(D\) write \(D\rightsquigarrow D'\) if the change is possible on its labeled vertices by an endomorphism of \(A\). Equality of images is allowed until injectivity is established. This relation commutes with restrictions and relabeling and admits composition, by base homogeneity. We have **forward** extension on larger inputs, not necessarily backward extension. In particular every Ramsey table below is a table of forward changes. In a chart with finitely many fixed markers and specified output there, one may take coherent output diagrams on all finite inputs retaining the markers, by the simultaneous Ramsey argument of §1 of the companion. For linear orders with colors use ordinary finite Ramsey, blowing up points to lists of all colors as in that argument. For posets use the colored linearly extended poset theorem there. A restriction to the passive vertices, forgetting the markers, still gives a forward change on every allowed finite input. When working over a named point, we use only changes fixing that point, and retain it also when forgetting the other markers.

## 2. Circular inputs

Measure the circle in units making its circumference \(k=2,3\) and the arrow length bound 1. Fold the \(k\) consecutive unit sectors onto one interval, writing \(c_i\in\mathbb F_k\) for the sector and \(\prec\) for the order of the fractional positions. All colors are dense and there are no ties; all finite colored words occur. Use signed values in \(\mathbb F_3\) for \(S(3)\), with \(1\) denoting the forward arrow and 0 a nonedge. For \(S(2)\) use values in \(\mathbb F_2\), with 0 denoting the forward arrow and 1 the reverse. On distinct vertices the formulas are
\[
 R_{xy}=d_{xy}+c_x-c_y,\qquad
 d_{xy}=\begin{cases}
 1 & k=3,\ x\prec y,\\
 -1 & k=3,\ y\prec x,\\
 0 & k=2,\ x\prec y,\\
 1 & k=2,\ y\prec x .
 \end{cases}
\]
The three-edge cyclic sum is 1 on each cyclically increasing triple and respectively \(-1\) or 0 on decreasing triples. Thus the cyclic order of the folded word is intrinsic. One may rotate any suffix \(U\) to the front, adding 1 to its colors, and shift all colors together; these chart changes preserve \(R\). In particular any chosen point can be placed last.

If an endomorphism identifies an arrow, repeat identifications as long as an arrow remains, using homogeneity to orient each chosen pair. Every tuple then maps to an independent set, giving a unary case: use a maximum independent set, of size one for \(S(2)\) and two for \(S(3)\) (three gaps each at least 1 would force forbidden sector ties). If in \(S(3)\) a nonedge can be identified, repeat until a tournament remains. Such tournaments are transitive, since three positive distances less than 1 cannot add to a full turn of length 3. Thus there is a reduction to a dense linear order on an arc shorter than 1. From now on assume endomorphisms injective and that not every tuple maps into a transitive tournament (else again use the temporal case).

Take any table of forward changes on all colored words, with \(R'_{xy}=F_{ij}\) for \(x\prec y\) of colors \(i,j\). Such tables arise on each single gap between markers in a coherent map. Every row and column of \(F\) is injective. For example add a last dummy of fixed color \(t\), move its image to the last position in the output chart and normalize its color to zero. On the other vertices this gives output colors \(i\mapsto F_{it}-d_{\rm forward}\). For a row use a first dummy instead. A noninjective map on a palette of size 2 or 3 compresses all words to a single color in at most two passes, by shifting the remaining colors to a colliding pair. A one-color word is a transitive tournament.

For \(k=2\) a Latin table gives \(R'=R\) or its reversal. For \(k=3\) it gives \(F_{ij}=a i+bj+s\) with \(a,b=\pm1\), since after normalization there is a unique Latin square of size 3. The cyclic sum on an increasing triple is \((a+b)j+s\) with \(j\) the middle color. It cannot vanish for any \(j\). Hence \(b=-a,\ s=\pm1\); the effect on charts is
\[
                      (d,c)\longmapsto (s d, a c).                       \tag{1}
\]
If \(s=-a\), apply (1) twice, rotating any suffix \(U\) of the intermediate order before the second application. The resulting signed diagram has chart
\[
                  (d,c+(a-s)1_U).
\]
Indeed the rotation changed the intermediate order to \(s d-\partial 1_U\) and the intermediate colors to \(ac+1_U\). Such moves permit all color changes at fixed order: the coefficient is nonzero and differences of nested suffixes of the intermediate order isolate singletons. Negative multiples use repetition, not inverse endomorphisms. This contradicts noncompression. Thus **each gap table is identity or global arrow reversal**.

### 2.1. From single gaps to all passive vertices

Consider a coherent anchored map, with one of these two effects on each open gap including the two exterior ones. Write \(\epsilon_p=+1\) for retaining and \(-1\) for reversing in gap \(p\); this also records the folded order direction even when arithmetic is modulo two. For a point \(y\) outside that gap with its input data held fixed, \(R'_{xy}\) for \(x\) in the gap depends only on the color \(i\) of \(x\). In fact
\[
                        R'_{xy}=\epsilon_p i+D_y.                         \tag{2}
\]
To see this, compare \(x\prec x'\) of arbitrary colors \(i,j\) within that gap. The cyclic sum around \(x,x',y\) differs from its fixed within-gap direction value by a difference of values of the function \(v(i)=\epsilon_p i-R'_{xy}\). For \(k=3\) nonconstant \(v\) would allow zero by choosing \(i,j\) in a suitable order. For \(k=2\) nonconstant \(v\) would reverse the prescribed comparison exactly on unequal \(v\)-values. On three points of colors \(i,j,i\) with \(v(i)\ne v(j)\) this violates transitivity of the linear order obtained by cutting the output circle at \(y\). This proves (2). For two different passive gaps \(p<q\), using (2) also from the other side gives
\[
                    R'_{xy}=\epsilon_p c_x-\epsilon_q c_y+D_{pq}
                    \quad(x\in p,\ y\in q).                              \tag{3}
\]

Restrict to just these two gaps, discarding anchors. Any word split into an initial block and final block is allowed, with arbitrary colors. If needed postcompose with simultaneous reversal so the first block is unchanged: a reversal is available on every finite input whenever a reversing gap exists, by using that gap alone. Formula (3) means the effect may be charted with the two blocks still in this order, the first unchanged, and the second either unchanged in order or reversed in order, with colors
\[
                        c_y\mapsto \eta c_y+t,
\]
where \(\eta=+1\) in the first case and \(-1\) in the second, and \(t\) is a fixed offset. This follows by checking all within- and cross-block pairs in the displayed chart, so it requires no assumption about where a particular ambient cut has landed.

If \(\eta=+1\) and \(t\ne0\), this changes colors on arbitrary final blocks, giving monochromatic words. If \(\eta=-1\) and \(k=3\), shifting input colors globally by \(b\) and undoing that common shift in the output makes the offset \(t-2b\) arbitrary. On a singleton final block we can therefore change its color arbitrarily. Any vertex can be made the singleton final block by a chart rotation, so this again gives monochromatic words (rotate back after each change).

For \(\eta=-1,\ k=2\), the same singleton test excludes \(t\ne0\). If \(t=0\) the rule reverses an arbitrary suffix while leaving colors fixed. In particular one can swap any adjacent pair preserving each point's color: rotate the tail after the pair to the front, reverse the last two positions and undo the rotation. Empty blocks are also permitted by restriction. These swaps allow arbitrary permutations of the order at unchanged colors. A chart rotation followed by restoration of the order by these swaps then allows a color shift on any suffix, again a contradiction.

We conclude that all gaps have the same sign, and that on all passive vertices the effect is simultaneously identity or reversal, by (3) and the zero-offset conclusion. Normalize to identity using the available reversal if needed.

### 2.2. Markers

In this normalization (2) says the difference from the original \(R_{xy}\) is constant for \(x\) in one gap, \(y\) a fixed marker. If nonzero, restrict to that marker and the gap. This allows changing the color of a single designated point at an otherwise unchanged word, since that point can be placed on the required side of the word and given the prescribed color by a chart rotation and a global shift. Repetition and rotation back again permit arbitrary monochromatization. Thus all marker/passive pairs are unchanged. For two markers choose one passive probe on each of the two complementary folded arcs between them. The cyclic positions of each marker relative to the two probes are known from the unchanged triangles through the probes. The markers lie on opposite arcs, so this forces their relative cyclic order with either probe. The corresponding cyclic sum and two unchanged pairs determine the marker pair. This works over every finite anchor match by enlarging the input with probes.

Thus every endomorphism in the unreduced circular cases preserves all arrows and nonedges or reverses all arrows and preserves nonedges.

## 3. Twisted-poset inputs

Use the companion's notation. A chart has a poset \(d\), colors \(c\in\mathbb F_3\) and \(R=d+\partial c\); untwisting at \(z\) gives the order \(d^z_{xy}=R_{xy}-R_{xz}+R_{yz}\) with colors \(R_{xz}\) on the other points. If an arrow can be identified, as before we can reduce any tuple to an independent set and pass to pure equality. If a nonedge can be identified, reduce to tournaments.

The tournament subage of \(P(3)\) is precisely the age of \(S(2)\). Here is a coordinate verification. Anchor a tournament at \(z\); the points \(X\) pointing to \(z\) have color 1 and the points \(Y\) pointed to by \(z\) have color \(-1\). Each class is a chain in \(d^z\). Across them only \(y<x\) or incomparability can occur for \(x\in X,y\in Y\), since \(x<y\) would give a nonedge. The arrow \(x\to y\) holds exactly when \(y<x\). Interleave the two chains in fractional order so that \(y\) precedes \(x\) exactly then; this is possible since the \(Y\)-predecessor sets are nested initial segments as \(x\) increases. Take \(z\) first at color 0 of the folded two-sector word, \(Y\) in its sector and \(X\) in the other. The arrows agree. Conversely the same rule from an arbitrary folded two-sector word starting at \(z\) gives a poset: within each class use its order; the only strict cross-comparisons go from \(Y\) to \(X\) in increasing fractional order, ensuring transitivity. Therefore this is exactly the claimed subage, and a countable induced copy of \(S(2)\) exists by universality. Section 2 applies to the restriction. Consequently assume endomorphisms are injective in what follows.

There are three more immediate reductions, if every finite input can be mapped to the indicated subage:
* charts with one color: the ordinary generic poset;
* charts with antichain order: the partition into three infinite unary classes with arrows prescribed by the color differences;
* charts with chain order: \(S(3)\), by the formulas in §2.

Copies with the full indicated ages exist by universality; in particular each countable chart can be realized in the colored poset. Assume that none of these reductions is available.

### 3.1. Forward Latin tables

On arbitrary colored posets with an auxiliary linear extension, consider a table of forward changes
\[
 R'_{xy}=F_{ij}(p),\qquad i=c_x,\quad j=c_y,\quad x\prec y,\quad p=d_{xy}\in\{0,1\}.
\]
It is crucial that in the forward setting one may test **both** \(F(0)\) and \(F(1)\) with dummies. A last dummy incomparable to the whole test, respectively above all points, yields by untwisting an output chart with colors \(i\mapsto F_{it}(0)\), respectively \(i\mapsto F_{it}(1)\), for a dummy color \(t\). Use a first dummy, incomparable or below, for the negatives of rows. A noninjective color map would give the pure-poset reduction in at most two passes, shifting the input colors as in §2. Both matrices are thus Latin.

Put \(F_{ij}(0)=a i+bj+c_0\) with \(a,b=\pm1\). Untwist by a last incomparable dummy of color \(t\). The poset values of incomparable pairs in increasing auxiliary order are \((a+b)j+c_0\). For any \(j\) with this nonzero, \(F_{ij}(1)=F_{ij}(0)\) for every \(i\): take a triple of colors \(i,j,j\) whose sole comparison runs from the first to the last and apply transitivity to the two consecutive output values.

If \(a=b\), equality of the matrices holds in at least two columns, hence everywhere by the Latin property. Choose \(a t=c_0\). Then the output has colors \(u_i=a i-c_0\), and its poset takes the value \(-u_j\) on every increasing pair of colors \(i,j\), regardless of the input comparison. The vertices of output color \(-1\) form a filter: each such vertex lies above all preceding vertices and can only be below a later vertex of that same color. Turn this filter, subtracting 1 on it from the colors. This is a chart change, not a purported inverse endomorphism. It merges \(-1\) with \(1\), leaving at most two colors. Shift the input colors before a second such pass so their new \(u\)-values lie in \(\{-1,1\}\). This gives a pure poset, excluded. If \(a=-b,\ c_0\ne0\), the two matrices agree everywhere directly by the triple test, and the untwisted order is a chain, excluded too.

Thus \(F_{ij}(0)=a(i-j)\). In the untwisted output, incomparable points stay incomparable and comparable pairs have values \(B_{ij}=F_{ij}(1)-a(i-j)\). Any one row has all its nonzero values of one sign, by using two incomparable successors of a vertex, and dually for columns. Since \(F(1)\) is Latin and so affine in the two colors, \(B\) is affine as well. If it varied in either coordinate, a row or column would take both signs. It is constant; the value 0 gives the antichain reduction. A nonzero value \(s\) gives (1) on poset charts. For \(s=-a\) the same two-pass argument as in §2, now turning an arbitrary filter in the intermediate order, gives arbitrary color changes and a pure poset. For clarity, this poset turn (unlike the circular chart rotation) takes \(s d\) to \(s d+\partial 1_U\) and \(ac\) to \(ac-1_U\), giving the final color shift \((s-a)1_U\), again nonzero. Thus every such forward table is \(R\) or \(-R\).

### 3.2. Lifting in the forward setting

Every endomorphism preserves all cyclic sums \(\delta R\) up to one simultaneous sign. To specify exactly why the lifting argument of §5 of the companion applies, replace every use there of equivalence by \(\rightsquigarrow\), as follows.

On the ordinary generic poset the injections \(f\) for which every finite labeled \(d,c\) admits an output \((f^*d,c')\) by a forward change form a closed monoid containing the ordinary order automorphisms. Here \(d\) is restricted to that finite set, and \(c'\) is allowed to depend on the input. Composition needs only forward composition and postcomposition on the poset by its automorphisms. It is the endomorphism monoid of the reduct naming all forward tuple images. By [Kompatscher–Pham, Proposition 21](https://arxiv.org/pdf/1603.00082#page=10) and the finite-list argument of the companion, it has only finite effects of Max unless it contains a constant or a collapse into a chain or antichain. Constants are excluded by injectivity, and the latter collapses are exactly excluded reductions above. In particular every finite effect satisfies the signed-gradient formula (1) of the companion.

Fix any finite anchor match by an endomorphism. Take a coherent forward map over its colored, linearly extended chart. On the countable generic linearly extended exterior, insert in each finite test a last incomparable dummy, untwisting the chosen output by it. The resulting order \(Q\) in each profile over the anchors is \(\pm d\) plus differences of a function of the individual colors, by §3.1 applied to that entire profile. Three-chains of colors \(i,j,i\) force this function constant. The comparable-twin interpolation of the companion now makes all exterior comparisons in \(Q\), including those to anchors, independent of the exterior colors: insert a twin of one exterior endpoint immediately on either side, with fixed color and unchanged remaining comparisons, and use transitivity in both placements. On the exterior plus at most one anchor this is a uniform forward effect, since any input colors can be prescribed by an overall shift at the single retained anchor. Correct the exterior order on finitely many probes by an inverse **ordinary Max permutation**, not an inverse endomorphism: a three-chain fixes the corrected sign, a predecessor and a successor of each anchor force its remaining constant gradient difference to vanish, and middle points or incomparable predecessor tests force all anchor comparisons. Thus the anchor output has signed cyclic sums as claimed. This uses exactly §§5.2–5.3 of the companion, with the correction only an order calculation. One nonzero triple fixes the sign over the entire domain.

### 3.3. Eliminating the remaining gradients

Suppose an endomorphism preserves \(\delta R\) with positive sign. Fix any \(z\) and postcompose by a base automorphism so that \(z\) is fixed. It now preserves the full untwisted order \(d^z\) on the complement, which with its colors \(R_{xz}\) is the generic three-colored poset. Base automorphisms fixing \(z\) are exactly its color-preserving automorphisms. Take an arbitrary finite anchor action there and a coherent forward extension preserving \(d^z\), with an auxiliary linear extension. Throughout, the partial changes used in this canonization are restrictions of endomorphisms fixing \(z\) and preserving \(\delta R\), by composing with these base automorphisms.

For a passive profile \(p\) let \(f_p\) be its map on colors. All colored blocks fit this profile. On forgetting \(z\) and the anchors we obtain the forward table \(d+\partial(f_p(c))\) on these blocks. By §3.1 it has to be \(R\), since \(-R\) has opposite cyclic sum on a chain. Hence \(f_p(c)=c+t_p\).

All \(t_p\) are equal. Indeed the profile graph of the companion §6 is connected by deleting predecessors, deleting successors and changing the empty gap. Two adjacent profiles can be applied on any ideal and its complementary filter: their predecessor and successor inclusions permit the comparisons and there is no forced cross-comparison. Different shifts on such a pair would thus permit a nonzero color shift on any filter at unchanged order, after subtracting one common shift from the chart. As before this gives the pure-poset reduction.

Subtract the common shift from the output chart on forgetting \(z\). There is now no change in any passive color. Any remaining discrepancy at one anchor permits changing that color in every context: amalgamate the context with the anchor diagram over just that point, then restrict to the chosen point and the context. A global shift of input colors fits any desired initial color at the chosen point. A nonzero discrepancy thus allows an arbitrary single-point recoloring by repetition, again impossible. Consequently all pairs of anchors apart from \(z\) keep their signed \(R\)-values. As \(z\) was arbitrary this proves preservation of \(R\).

If \(f\) has the negative sign on \(\delta R\), then \(f\alpha f\) preserves \(R\) for every base automorphism \(\alpha\). Hence if two ordered pairs have images under \(f\) of the same type, they already had the same type: use \(\alpha\) carrying the first image to the second, and compare \(f\alpha f\) with \(f^2\). There are three pair types and every input type occurs, so \(f\) permutes these types. It fixes the unique self-converse type, and must reverse arrows by its negative triple sign.

This completes the forward analysis: in all three unreduced cases every endomorphism preserves the signed structure or reverses it globally.

## 4. Hardness when reversal is present

Let the base be any one of the three structures, with automorphism group \(\Gamma\). It admits a global reversing permutation, by reflection for the circles or duality and color negation for the twisted poset. If a reversing endomorphism of \(A\) exists in an unreduced case, the global reversing permutation also preserves every relation on every finite tuple by homogeneity; its square is a base automorphism, so it belongs to \(\operatorname{Aut}(A)\). Thus \(\operatorname{Aut}(A)\) consists of the base automorphisms and all reversers. If none exists it is \(\Gamma\) itself. Every endomorphism in either case locally agrees with an automorphism, so **each single tuple orbit is pp-definable** by §1. We do not assume arbitrary unions of orbits are pp-definable.

Here assume reversal is present. We pp-define
\[
 \operatorname{Same}(x,y;u,v):
 \quad (x\to y\ \land\ u\to v)\quad\text{or}\quad(y\to x\ \land\ v\to u).
\]
We give a single four-point orbit \(O\) and a fixed path length \(m\) on ordered-pair vertices, with adjacency \(O\), such that any two forward arrows are joined by a walk of length \(m\). Every step requires both edges oriented the same way, and the same construction applies to reverse arrows by reversal. A pp formula existentially specifying exactly this many steps then gives \(\operatorname{Same}\), even on pairs sharing endpoints.

For \(S(k)\), take the orbit of the transitive four-tournament in order \(x,y,u,v\), so its reverse is included. Two arrows laid out consecutively in an arc shorter than 1 realize the positive step. To connect two arbitrary forward arrows, put a tiny first auxiliary arrow just after the end of the first, still within distance 1 of its start, and a tiny last auxiliary arrow just before the start of the second, still within distance 1 of its end. These may be joined by twelve positive steps. Indeed take increasing real lifts of their starts at distance in \([k,2k)\) by allowing a full turn if necessary. Equally space twelve increments between the starts, of sizes between \(1/6\) and \(1/2\) inclusive. Approximate the eleven intermediate starts by available points and take very short forward arrows there. All inequalities are open with slack (the first and last auxiliary arrows may also be taken shorter than \(1/100\)); density suffices. This gives \(m=14\) including the two terminal steps.

For \(P(3)\), take the orbit of two disjoint forward arrows with all four cross-pairs nonedges, so again including simultaneous reversal. In any input chart a forward arrow \(x\to y\) with colors \(i,j\) may be extended by a new forward arrow of common color \(k\) with these nonedges. For the two new points the comparisons from \(x,y\) in the underlying order must be \(k-i,k-j\), respectively. If \(i=j\), any \(k\) works; for \(i-j=1\) take \(k=i\) (the original pair is incomparable); for \(i-j=-1\) take the third color (place the new chain strictly between \(y<x\)). These extensions work over all other vertices by colored-poset amalgamation over the pair. Thus each endpoint arrow of the desired walk has a neighbor of common color and in two steps can reach an arrow with both colors zero. The two latter arrows have a common neighbor, a fresh color-zero chain incomparable to the existing order. This gives \(m=6\).

Regard oriented pairs as Boolean signs. We can copy a sign to any fresh pair by \(\operatorname{Same}\). To test not-all-equal on three signs, copy them to the cyclically listed pairs of a triangle and impose that a fourth point has the same arrow direction toward all three vertices, using \(\operatorname{Same}\). Require actual arrows where necessary by \(\operatorname{Same}(p;p)\). The resulting tournament cannot have a cyclic triangle: in \(S(k)\) a one-sided neighborhood lies in a unit arc, and in \(P(3)\) untwisting at the fourth vertex leaves the three comparisons unchanged and in a poset. Conversely any mixed signs on the triangle give a transitive triple, and its extension by a source is available in all three structures. This defines Boolean not-all-equal, denoted NAE.

Use one reference pair \(r\) as true and three oriented pairs as a color code, taking a bit to be 1 when it has the reference sign. NAE on the three bits and NAE on each pair of them with the reference enforce exactly one 1. In the adjacency formula for two codes require their reference signs to agree, impose code validity, and use NAE with the reference on each corresponding pair of bits, forbidding simultaneous 1. Every nonisolated code maps to its unique 1-position and adjacent codes map to distinct positions. Conversely choose three representatives with one common reference sign. This is a pp-construction of \(K_3\).

## 5. Hardness with no reversal

Here the arrow \(x\to y\) itself is one pp-definable orbit. We spell out an order gadget with the parameter-free pp-power conclusion rather than relying solely on named-template NP-completeness.

### 5.1. Two bands on \(S(k)\)

Take three boundary points with \(a\to b,\ a\to d,\ d\to b\). In lifts with \(a<b<a+1\) these satisfy \(a<d<b\). This follows because the two-step path has total length less than \(2\le k\), so cannot wrap past the lifted endpoint. Low points \(x\) satisfy \(a\to x\to d\); high points \(u\) satisfy \(d\to u\to b\). These are exactly the two open intervals of the short arc.

Take a low pair \(x,y\) and a high pair \(u,v\). Impose a directed path of exactly \(k\) arrows from \(x\) to \(y\) and another from \(u\) to \(v\), and require the first internal point of the low path to point to the first internal point of the high path. This tests that the pairs have the **same strict comparison sign**. Indeed a path starting and ending at the same point would require at least one full turn, impossible with \(k\) steps of length less than 1. For \(x<y\) the first internal point lies in \((x,y)\). For \(x>y\) use the endpoint lift \(y+k\); the remaining \(k-1\) steps force the first internal point into \((y+1,x+1)\). Both placements are realizable, by a small strictly increasing path in the first case, or \(k\) equal positive increments shorter than 1 in the second, approximating internal points by density. The same holds for the high path. Thus each first point is in its own band or that band translated by one. The forward circular distance from the low to the high first point is less than 1 exactly when the two shifts agree.

This gives equality of arbitrary low comparison signs by comparing both to a common fresh high pair. Signs can be pinned by the direction of an arrow in the low band. NAE is now realized by copying signs to the three cyclic comparisons of fresh low points: precisely the mixed patterns are linear orders. The same three-bit exactly-one code as in §4 therefore gives \(K_3\), with true pinned to increasing order. Include the boundary labels in each vertex of the pp power and identify them in the adjacency predicate; distinct frames give no edges between them. The reverse homomorphism uses one common frame and three representatives. All needed choices can be made with fresh auxiliary points, since the finite systems used above employ open intervals and strict inequalities.

### 5.2. Using the two-sector gadget in \(P(3)\)

We use the Bodirsky–Nešetřil [Proposition 6, Figure 4](https://iti.mff.cuni.cz/series/2005/244.pdf) device for requiring adjacency of two points \(x,y\) by arrows alone:
\[
             \exists a,b\quad a\to b,\quad x\to b,\quad b\to y,\quad
                                    y\to a,\quad a\to x .
\]
A direct check in our coordinates: equality of \(x,y\) is impossible. Untwisting at \(b\) gives \(a<x\), \(a\perp y\) and the comparison from \(x\) to \(y\) equal to \(R_{xy}+1\). This is a poset exactly when \(R_{xy}\ne0\); the converse realization follows from the untwisting criterion and homogeneity.

Apply the pp-power formula of §5.1 for \(k=2\), requiring all different formal vertices of that finite construction (after the stated identifications) to be pairwise adjacent by this gadget. The gadgets' own witnesses are not subjected recursively to that requirement. In any solution those formal vertices thus form a tournament, realizable in \(S(2)\) by §3. Hence the same decoding works: in particular the low signs are the actual arrow directions and are determined by the code tuple itself. Conversely choose the three representatives over one frame with pairwise disjoint nonframe coordinates in an \(S(2)\) copy. All tests on a pair of different representatives can be realized there with the required distinctness by the open choices in §5.1. Each additional adjacency test then has independent witnesses in \(P(3)\). This completes the pp-construction.

All reductions and hard alternatives are now accounted for, proving the theorem.
