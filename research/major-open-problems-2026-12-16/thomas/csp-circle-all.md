# Arbitrary integer sector circles: a CSP dichotomy by palette descent

**Theorem.** For any integer \(k\ge2\) take a countable dense subset of the circle of circumference \(k\) with no two points differing by an integer. Give it arrows \(x\to y\) when the positive angular distance from \(x\) to \(y\) is strictly between 0 and 1. Denote this structure by \(S(k)\). Every finite-signature relational reduct (same domain, parameter-free first-order definitions, arbitrary fixed arities) pp-constructs \(K_3\) and has NP-complete CSP, or has polynomial-time CSP. The same holds with all \(k\) distance bins available for first-order definitions. This is a fixed-template theorem, not an algorithm for classifying formulas.

The circular cases \(k=2,3\) are redundant with the [companion on the two small circles and the twisted poset](csp-p3.md). Here the alphabet may have composite size and a compression may initially land in a completely arbitrary subset of colors. In particular we may not assume that shifts of a colliding pair merge the remaining palette. The descent in §2 resolves this. We use §1 of that companion for standard reductions, the temporal dichotomy (including the equality case), and the elementary pp orbit test. We recall the hard gadgets to clarify the dependence on \(k\).

## 1. Charts, reductions and canonical forward changes

Cut consistently and write the points by their fractional-part order \(\prec\), with sector colors \(c_x\) in \(\mathbb Z/k\); all colors are dense. On distinct points write
\[
 R_{xy}=c_x-c_y+1_{y\prec x}.
\]
Thus \(R_{xy}\) is the negative of the floor of the positive angular distance, taken modulo \(k\), and \(R_{yx}=1-R_{xy}\). In particular zero is the forward arrow. This recodes the companion's convention for \(k=3\). All bins are first-order definable: for distinct points a path of exactly \(j\) arrows, \(1\le j\le k\), exists just for distance less than \(j\), by lifting and using density. No integer distances arise.

The cyclic sum \(R_{xy}+R_{yz}+R_{zx}\) is 1 on cyclically increasing triples in the fractional order and 2 on decreasing ones, distinct even modulo two. Hence two finite labeled colored words represent the same diagram if and only if they differ by rotating a suffix to the front, **adding 1** to its colors, and/or a global color shift. Indeed rotations preserve the pair values, the cyclic order is intrinsic, and in the same order the colors are determined up to a common shift. This holds also on at most two points. Every word occurs. Every one-point extension can be matched over any realization: rotate and shift the extended chart to align the old subword and insert in the indicated gap. Back-and-forth gives homogeneity for the bin expansion (not claimed for the arrow language alone). Reversing the fractional order and negating colors realizes the global reflection \(R\mapsto 1-R\). A fixed reduct \(A\) is in NP as a CSP, by guessing the equality pattern and colored word and checking the finite type tables.

Work with forward changes by endomorphisms of \(A\) on finite labeled bin diagrams, allowing equality of images. These compose on matching diagrams, by bin homogeneity; we can forget points or change charts at will. If every finite tuple has a forward image realizable in a fixed subdomain with oligomorphic induced template, then \(A\) is homomorphically equivalent to that restriction, by compactness of the tree of partial homomorphisms modulo target automorphisms. Both the CSP and pp-constructibility of \(K_3\) transfer (apply the homomorphisms coordinatewise to a pp power). The same compactness argument shows that if all endomorphisms agree on finite tuples with automorphisms then each single tuple orbit is pp-definable: use a finite positive diagram ruling out each of the finitely many other target orbits. See the companion §1.

Use coherent forward tables over any fixed marked word and prescribed forward image there. On passive points, the output equality and bin of a pair depend only on their input colors, gaps between the markers (including exterior gaps), and relative order. This elementary canonization follows by placing long chains of lists containing every color in each gap; use finite Ramsey and its finite product form to homogenize the outputs on individual lists and pairs of distinct lists for all choices of colors, including the pairs with markers. Read test words with at most one element per list. Arbitrarily large such tests give one coherent table by finite pigeonhole. The product form follows by thinning factors successively, recording all assignments in the other factors as finite vector colors and choosing initial sizes backwards. With no markers, if every input admits a forward image in some fixed palette, one can also record the actual output word there (colors, comparisons and equalities) in the same construction. We only need forward realizability on finite tests, not an inverse endomorphism.

If any canonical table identifies two differently positioned letters of specified colors \(i,j\) within a single gap, then every pair of letters of color \(i\) in that gap can be identified by adding a common later \(j\) (use the earlier color as \(i\)). On deleting markers and dummies this is possible in any word. Every tuple with more than \(k\) different points has a same-color pair, which a global shift takes to color \(i\). Iterating merges gives at most \(k\) images. There is then one fixed finite subtemplate into which every tuple maps: choose one representative for each of the finitely many bin types of at most \(k\) points; if no representative suffices, take the union of a failing tuple for each. The finite CSP dichotomy with its pp alternative applies (or use the finite unary-base case in the companion §1). Henceforth every single-gap table is injective there. Moreover no gap letter can collide with an outside vertex: two letters of its color in that gap would collide with the same vertex. This does not yet rule out collisions between markers.

## 2. Minimal palettes

Induct on \(k\), with one color as the ordinary temporal case. Choose \(U\subseteq\mathbb Z/k\) of minimum size \(r\) such that **every** finite tuple admits a forward image charted with colors in \(U\). A fixed copy is supplied by the points of those colors in the original chart. If \(r=1\), the restriction is first-order definable in a dense linear order and the temporal dichotomy applies. Suppose \(2\le r<k\).

Take a canonical unmarked table recording actual output words on \(U\), as in §1. It is injective on positions; the output colors are given by a map
\[
 f:\mathbb Z/k\longrightarrow U.
\]
The output order is a priority ordering of blocks of input colors, each block reading the original order or its reverse. To verify this, within one color the direction is fixed. Two colors either have fixed priority or interleave, meaning their comparison is determined by the order of the input positions with a common sign. In the latter case a word of the form \(i,j,i\) or \(j,i,j\) forces the two internal directions to agree with that sign. Interleaving is transitive by placing the intervening color between the other two in either input order. Fixed priority between the classes is well-defined and transitive by the linear order property.

For every \(a\in\mathbb Z/k\),
\[
 f_a:U\longrightarrow U,\qquad i\longmapsto f(i+a)
\]
is a permutation: otherwise move every tuple first into \(U\), shift by \(a\), and apply the table to obtain a smaller fixed palette. In fact each \(U+a\) lies in one interleaving class. Otherwise the outputs obtained this way separate into two nonempty priority portions of colors \(L,S\) partitioning \(U\), all \(L\) before all \(S\). Rotate the suffix of all \(S\)-points to the front, adding 1 there, shift globally by any \(b\), and apply the table again. The outputs use only
\[
             f_b(L)\cup f_{b+1}(S).
\]
Minimality forces this to be all of \(U\) for each \(b\). Thus \(f_{b+1}(S)=f_b(S)\) for every \(b\). This is impossible since for even one \(i\in S\) the values \(f_b(i)\) cover \(U\) as \(b\) varies.

Consequently on arbitrary \(U\)-words the operation shift by \(a\) then apply the table acts as \(f_a\) with a single order sign \(\epsilon_a\). Its inverse is available by repeating this operation to finite order. For a word split into prefix \(B\) and suffix \(C\), first rotate \(C\) to the front as a chart change. Then shift by \(a\), apply the table, and undo the uniform operation \(f_a,\epsilon_a\). This leaves \(B\) unchanged, applies
\[
                       t_a=f_a^{-1}f_{a+1}
\]
to the colors in \(C\), and places \(C\) first or last, possibly reversing its internal order. These choices do not depend on the word: the sets \(U+a\) and \(U+a+1\) either belong to the same interleaving class or to distinct priority classes. In particular for singleton suffixes each operation is a bijection on labeled words of any fixed length, invertible by forward repetition at that length.

The group generated by the \(t_a\) is transitive on \(U\): \(f_{a+1}=f_a t_a\), while \(f_a(i)\) ranges over \(U\) for any fixed \(i\). If every operation places \(C\) last, we can make each word monochromatic. Starting at the final position, grow a constant-color suffix by mapping its common color to that of the preceding letter; any internal reversal is harmless. Products of the \(t_a\) including inverses are available on a constant-color suffix by repetition. The final monochromatic chart can be shifted to one fixed color, contradicting minimality.

Thus some operation moves the last letter to the front. It follows that **no** forward permutation of just the last letter's color at unchanged order can be nontrivial. Indeed take any designated letter to the last position by repeatedly moving the letters *after* it to the front. Its own color has not yet changed. Apply the proposed local permutation, then undo the positional moves by their finite-power inverses; only the designated letter's color changes. A move \(i\mapsto j\ne i\) would eliminate every occurrence of \(i\) separately, contradicting minimality. It follows that all last-keeping \(t_a\) are identities and all last-to-first \(t_a\) are equal: composing one last-to-first move with the inverse of another would give such a local permutation. Their common value \(t\) is therefore a single \(r\)-cycle by transitivity.

Relabel \(U\) by \(\mathbb Z/r\) so \(t\) adds 1. We can now rotate an arbitrary suffix to the front adding 1 in these new labels, by repeated singleton moves. Taking the entire word gives a global color shift as well. These moves are reversible on each finite word length. Thus two words giving the same \(S(r)\) bin diagram are mutually reachable by forward changes on their original \(S(k)\) diagrams. All relations of \(A\) restricted to \(U\) are constant on the \(S(r)\) bin types, including repeated positions. Since the relabeled colors are dense, the restriction is a first-order reduct of \(S(r)\). The homomorphic equivalence in §1 and induction apply. This finishes all genuine compressions.

## 3. No palette compression

Assume \(r=k\). On increasing input pairs of colors \(i,j\) within one passive gap let the output bin be \(F_{ij}\). This table is Latin. Indeed a last dummy of fixed color \(t\), placed last also in the output chart with output color zero, gives output colors \(i\mapsto F_{it}\). A first dummy similarly gives the negative of a row. A collision would compress the palette on every word.

For every increasing triple of colors \(i,j,l\) the cyclic-sum condition gives
\[
                        F_{ij}+F_{jl}-F_{il}\in\{0,1\}.
\]
Fix \(j,l\) and sum over \(i\) modulo \(k\); the sum is zero by the Latin property. Thus these \(k\) bits are all the same. Likewise they are constant in \(l\) for fixed \(i,j\), so they equal \(v_j=F_{jj}\). With \(u_i=F_{i0}\) we obtain
\[
                       F_{ij}=u_i-u_j+v_j.
\]
Both \(u_i\) and \(u_i-v_i\) are permutations. Subtracting 1 on a subset of a full cyclic palette preserves bijectivity only on the empty or full subset. Thus \(v\) is constant. The forward operation on every word applies the color permutation \(u\) and order direction \(\epsilon=1-2v\). Again its inverse is available by finite repetition.

Rotate a singleton final letter of color \(i\) to the front adding 1, use this operation, undo the position change in the output chart (move first to last subtracting 1 for positive direction, or last to first adding 1 for negative), and apply the inverse operation. This changes only the last color, to
\[
                         u^{-1}\big(u(i+1)-\epsilon\big).
\]
If it ever differs from \(i\), one can change just that color at any designated occurrence: rotate the tail after it to the front, apply the rule and restore the tail. This eliminates \(i\) from all words. Hence \(u(i+1)=u(i)+\epsilon\), and every single-gap table acts on bins as identity or simultaneous reflection \(R\mapsto1-R\).

### 3.1. Across different gaps

For a fixed marker action take a coherent table over it. In gap \(p\) denote the direction by \(\epsilon_p\), retaining it as a sign even for \(k=2\). For any outside vertex \(y\) with input data fixed, the output bin \(R'_{xy}\) from a gap letter \(x\) of color \(i\) satisfies
\[
                          R'_{xy}=\epsilon_p i+D_y .
\]
Indeed for two increasing gap letters of colors \(i,j\) the cyclic sum with \(y\) equals the fixed direction value (1 or 2) plus \(w(i)-w(j)\), with \(w(i)=\epsilon_p i-R'_{xy}\). For \(k\ge3\) both orders of the colors are permitted, so a nonzero difference would have to equal its opposite and simultaneously be \(1\) or \(-1\), impossible. For \(k=2\), unequal \(w\)-values toggle the prescribed comparison exactly on unequal values. The word \(i,j,i\) would yield a directed cycle in the linear order obtained by cutting the output fractional circle at \(y\). This proves the formula. Thus for two gaps \(p<q\),
\[
                  R'_{xy}=\epsilon_p c_x-\epsilon_q c_y+D_{pq}
                     \quad(x\in p,\ y\in q).
\]

Use only these gaps and discard all markers. Every split word is available. If necessary postcompose with simultaneous reflection, available as a forward rule on all words from any reflecting gap, so that the first block is unchanged. By the formula the output can be charted with the two blocks still in order, second block retained or reversed with colors \(\eta c+t\) for the corresponding sign \(\eta\) and fixed offset \(t\). This chart realizes exactly the indicated within- and cross-block bins. On singleton suffixes any nonidentity color permutation is impossible by the designated-letter elimination above. Thus either \(\eta=+1,t=0\) or \(k=2,\eta=-1,t=0\).

In the latter case we can reverse any suffix at unchanged colors. This swaps any adjacent letters: rotate the tail after them to the front, reverse those last two letters and restore the tail. Arbitrary permutations of positions are therefore allowed at unchanged colors. A chart rotation followed by restoration of order by such permutations now changes just the final letter's color, also impossible. It follows that all gaps have the same sign and all passive pairs have the corresponding simultaneous bin action. Normalize to identity by the available reflection if needed.

### 3.2. Markers

In this normalization the difference from the original bin between a fixed marker and letters of a single gap is constant. If nonzero, retain just that marker and the gap. This would allow changing one designated letter's color by a nonzero amount in any word: rotate the word to put that letter first or last as required, apply a global shift to match the marker color, make the forward change, and undo the shift and rotation. Elimination is again a contradiction. Thus all marker/passive pairs are unchanged. For two distinct markers insert passive probes in both complementary fractional arcs between them. The triangles of each marker with the two probes have unchanged bins. Their cyclic orders force the two output markers to lie on opposite arcs between the output probes. In particular they cannot coincide. Their relative cyclic order with either probe is forced, so the cyclic sum and two unchanged bins determine the marker pair as well.

Every finite marked action was arbitrary. Consequently every endomorphism is injective and preserves all bins or reflects all of them simultaneously: the sign is determined by one triple, using the two different possible cyclic sums. If a reflecting endomorphism exists, an actual global reflection preserves all predicates, by homogeneity, and its square is a bin automorphism. Thus all endomorphisms agree locally with automorphisms. The automorphism orbits are the bin diagrams, or these diagrams modulo simultaneous reflection, and individual orbits are pp-definable by §1.

## 4. Hard alternatives

We give details to ensure a pp-construction, not just inferred hardness. In either case below one has pairs with two Boolean signs, definable validity, pp equality of signs, and a pp test of not-all-equal (NAE). Given a reference pair as true and three bit-pairs, NAE on the three bits and on each two of them with the reference requires exactly one bit to agree with the reference. For a graph on such codes impose validity and equal reference signs and, for each bit position, NAE on the two corresponding bits and the reference. This forbids the same 1-position. A nonisolated code maps to its 1-position, unused codes map arbitrarily, and three representatives with one common reference give the reverse homomorphism. These fixed pp-power constructions give \(K_3\).

**With reflection.** Use ordered pairs carrying an arrow in one direction, with its sign. The orbit of the transitive four-tournament in order \(x,y,u,v\), including simultaneous reflection, is a single pp test \(O(x,y;u,v)\). Each step by \(O\) requires matching signs, and any two forward arrows are joined by exactly \(4k+2\) steps. Indeed put a very short auxiliary arrow just after the end of the first and one just before the start of the second, each together with its endpoint arrow in an arc shorter than 1. Lift their starts in the increasing direction at distance in \([k,2k)\). Subdivide that distance into \(4k\) increments in \([1/4,1/2)\); approximate the intermediate starts by available points and take very short arrows there. All successive pairs of auxiliary arrows are consecutive in arcs shorter than 1. Reflection handles negative signs. Thus equality of signs, and validity by comparison to oneself, are pp. Copy three signs onto the cyclic comparisons of three vertices with one further vertex having arrows of the same direction toward all three. Its one-sided neighborhood lies in a unit arc, so these comparisons realize exactly NAE; conversely a transitive triple and a common source are available.

**Without reflection.** A forward arrow is itself a pp orbit. Take frame \(a\to b,\ a\to d,\ d\to b\) in a lift \(a<d<b<a+1\), forced since two steps have length less than \(2\le k\). Low points satisfy \(a\to x\to d\); high ones satisfy \(d\to u\to b\). Each defines the corresponding open subinterval. To compare a low pair \(x,y\) with a high pair \(u,v\), impose paths of exactly \(k\) arrows from \(x\) to \(y\) and from \(u\) to \(v\), and an arrow from the first internal low-path point to the first internal high-path point. Paths between equal endpoints are impossible. For \(x<y\) the first internal point lies in \((x,y)\), whereas for \(x>y\) it lies in \((y+1,x+1)\), by lifting the endpoint to \(y+k\) and using the upper bound \(k-1\) on the remaining length. Both patterns exist by equal subdivision and approximation. Likewise for the high path. The extra arrow is possible exactly for equal signs: when shifted alike the two first points are in the same short arc, in the prescribed order, whereas exactly one shift gives distance greater than 1. Compare low signs via a fresh common high pair; validity follows and NAE is realized by copying signs to the three cyclic comparisons of fresh low points, which admit exactly the mixed assignments. Include the frame in each code and equate the two frames in the adjacency predicate; use one common frame for representatives. This completes the proof.


The sector circles and nonhomogeneity of the arrow language at larger sector counts are discussed in [Pawliuk–Sokić, §3.2](https://arxiv.org/pdf/1712.09461#page=18). Those dynamical and structural results do not give the present all-reduct CSP theorem. There is no separate priority claim for the small-circle cases in the companion.
