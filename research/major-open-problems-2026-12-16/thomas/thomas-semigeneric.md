# Reduct finiteness for the semigeneric and generic countably multipartite tournaments

**Theorem.** Each of the following countable homogeneous digraphs has only finitely many parameter-free first-order reducts up to interdefinability:

1. the generic \(\omega\)-partite tournament;
2. the semigeneric tournament.

Moreover, in either case **every proper closed overgroup of its automorphism group preserves its partition into parts**. Thus every reduct except the equality structure up to interdefinability still defines that partition.

The first age consists of all finite complete multipartite tournaments, with nonedges within parts and one directed edge across each pair of parts. In the second age each \(2\times2\) rectangle between two parts must have an even number of arrows from the first to the second. Both limits have infinitely many infinite parts. For the structures and earlier results on EPPA and ample generics see [Hubička–Jahel–Konečný–Sabok](https://arxiv.org/abs/2401.12153). We do not assume any parts are named or that a reduct names the partition. This is a Thomas-conjecture case outside ordinary relational free amalgamation.

Write \(X\) for the vertices, \(R\) for the arrows, and \(x\equiv y\) for membership in the same part (including equality). Fix a closed group \(G\ge\operatorname{Aut}(X,R)\).

## 1. Fresh image parts

A **fresh cone** over a finite vertex set \(B\) consists of all vertices in a part not represented in \(B\), with one prescribed direction towards each member of \(B\). Any such assignment is possible. Moreover, every finite diagram in the age embeds wholly in this cone. Indeed use new parts, giving every new vertex exactly the same prescribed directions to \(B\); this preserves the rectangle rule when applicable, since rows to each old part coincide. Apply the homogeneous extension property.

We need the finite vertex Ramsey property in these two ages: for every finite diagram \(K\) and number \(c\) of colors there is a finite diagram in the same age in which every vertex coloring with \(c\) colors has a monochromatic induced copy of \(K\). Here is a direct proof. Suppose \(K\) has \(m\) parts and no part has more than \(q\) vertices. For \(m=1\) use the ordinary pigeonhole principle. Otherwise take \(L\) parts each of size \(cq\). Independently on each pair of parts choose a uniformly random allowed direction matrix. In the parity case every smaller allowed rectangular pattern extends to the larger matrix, for instance by repeating rows and columns; the unrestricted case is immediate. Therefore any prescribed matching on at most \(q\) chosen vertices per part has a fixed positive probability of giving the indicated block of \(K\).

In a fixed coloring at least \(L/c\) parts each have \(q\) sites in the same common color. Fix \(q\) such sites in each of these parts. Choose \(\Omega_{m,c}(L^2)\) different \(m\)-sets of these parts with no pair of parts reused: greedily choosing one \(m\)-set eliminates at most \(\binom m2\binom{L}{m-2}\) others including itself. Each trial on its selected sites realizes \(K\) with probability bounded below independently of \(L\), and the trials are independent since the unordered pairs of parts are disjoint. The chance a fixed coloring fails is at most \(\exp(-\Omega_{K,c}(L^2))\). Take a union bound over the \(c^{cqL}\) colorings.

Suppose \(G\ne\operatorname{Sym}(X)\). Then for every \(g\in G\) the image of every fresh cone meets infinitely many parts. Otherwise color the cone by the finitely many image parts; the vertex Ramsey property inside it sends an arbitrary given finite diagram by \(g\) into one part. All tuples of distinct vertices in one part are equivalent by homogeneity, so every two injective tuples of the same length would be \(G\)-equivalent. Closedness would imply the full symmetric group.

## 2. A split pair gives the full symmetric group

A transversal is a tuple using at most one vertex per part. On labeled finite tournaments put \(D\sim_{\rm tr}D'\) if transversal realizations are \(G\)-equivalent. This equivalence is well-defined by homogeneity and is preserved by restrictions and reindexing. Under the properness assumption it has the extension property for arbitrary one-vertex tournament extensions: when \(g\) witnesses an equivalence, take the indicated fresh cone over its input realization and choose a vertex whose image avoids the finitely many parts used at the output, using §1. The reverse extension uses \(g^{-1}\).

Consequently \(\sim_{\rm tr}\) is the finite-tuple orbit system of a closed overgroup of the countable random tournament's automorphism group. To see this, on the random tournament take all permutations respecting \(\sim_{\rm tr}\) between every input tuple and its image. This is a closed group by restriction and equivalence. Every prescribed finite equivalence extends to a member of this group by back-and-forth, using the extension just proved and the random tournament's one-point property.

If \(G\) breaks \(\equiv\), after inversion if needed choose \(g\in G\) splitting two different points \(x,y\) of the same part. Choose three more vertices, successively in new parts, each with the same direction to \(x\) and \(y\), and with all five images in distinct parts. The equal-direction condition is permissible and §1 permits the fresh images. The input pair can be interchanged fixing the three others by homogeneity. Conjugating by \(g\) therefore realizes on a transversal of five vertices a transposition fixing the other three.

By Bennett's classification of the random tournament reducts (Bennett, Rutgers thesis, 1997; see also [*Reducts of the Generic Digraph*, Theorem 5.5(ii)](https://eprints.whiterose.ac.uk/id/eprint/92912/1/Reducts_of_the_Generic_Digraph.pdf#page=20)), every proper such group changes edges only by a cut switch and possibly global reversal on finite tuples. In particular the parity of the number of changed edges on any three vertices is the same across all triples of the tuple: cut switches change zero or two per triple, and reversal changes all three. This property passes to compositions and closures. Our transposition changes parity on a triple containing the interchanged pair (their edge flips and their two edges to the third vertex either both flip or both stay), but not on the three fixed vertices. Hence all transversal tuples of equal length are \(G\)-equivalent.

Finally every finite tuple can be moved to a transversal. If a part is repeated, realize two chosen members of that part at \(x,y\) above and complete its other members there. For each remaining source part realize its first member using a fresh cone and pick its image in a part not previously seen. Complete that source part arbitrarily by the extension property of the original diagram. Each such completion is possible since every step realizes exactly the corresponding induced input subdiagram. The number of parts used by the output strictly increases: the selected source part contributes at least two, and each other part contributes at least one new image part. Iterate. We have reached a contradiction to properness. This proves the claimed partition preservation.

## 3. Two-sorted lifts of the two ages

Introduce the sort \(P\) of parts and the projection \(\pi:X\to P\). A finite substructure is **closed** when it contains the parent \(\pi x\) of every child \(x\) it contains. Parents with no selected children are allowed.

In the unrestricted case take the generic structure on these two sorts with arbitrary directed choices across child pairs of different parents (one arrow per such pair). Its reduct on \(X\) is the required limit, immediately by the one-point extension property.

In the semigeneric case take the generic structure on the two sorts with an arbitrary tournament \(T\) on \(P\) and arbitrary independent bits \(B(x,Q)\) for \(x\in X,\ Q\ne\pi x\). These are Fraïssé structures on closed substructures: outside a common closed overlap, all newly required direction choices or bits can be made arbitrarily. For children \(x,y\) in different parts define
\[
 R(x,y)= T(\pi x,\pi y)+B(x,\pi y)+B(y,\pi x)\pmod2.
\]
There are no arrows within a part. This gives the rectangle parity automatically. To check genericity on the child sort, add a child to an existing represented part \(I\) using an old child \(x_0\) of that part. Relative to every represented part \(J\ne I\) the desired row is either the old row of \(x_0\) or its complement by parity; choose \(B(x,J)\) accordingly. For a child in a new part \(I\), introduce the new parent and prescribe the existing children's bits \(B(y,I)\) freely, along with new tournament edges and the new child's row, to realize any desired directions. In both cases the corresponding finite extension is permitted in the two-sorted age. This proves the assertion.

Every proper \(G\) lifts uniquely to a group \(\widetilde G\) acting on \(X\sqcup P\), preserving both sorts and \(\pi\), by its induced action on parts. The lift contains the automorphisms of the indicated generic two-sorted structure, since these preserve the digraph. It is closed: a permutation limit of the lifts still preserves the sorts and projection, and its restriction to \(X\) belongs to \(G\). We finish by proving finiteness of the possible lifted groups.

## 4. A closed-substructure variant of the free-amalgamation table argument

This section proves the relative finiteness needed in §3. It spells out the modifications for the projection function: arbitrary subsets are replaced by closed subsets, and Ramsey inversion uses the pure parent-child **shapes**, not just chains.

Use an arbitrary auxiliary linear enumeration of all the points of a finite closed structure (parents and children). Its **shape** records the auxiliary order, sorts and projection, but no other colors. A diagram encodes one of the two enriched ages of §3 on a shape. Record a tournament between two parents, or an arrow between children of different parents, by a symmetric bit on that pair, set if the arrow goes backwards in the enumeration. Retain the unrestricted incidence bits \(B\) in the semigeneric lift. A subdiagram always means a restriction to a closed subset. The indexing order is not required to be preserved by the overgroups.

Both the shapes alone and the enriched diagrams are Ramsey classes for ordered closed embeddings. Indeed before adding the auxiliary order the **encoded** languages have unary sorts, a unary function with \(\pi p=p\) on parents, and, for the enriched ages, unrestricted relations on the specified permitted pairs. They are free-amalgamation classes over closed substructures: no cross-pair bit is required to be set. For the directional data this default means a forward arrow, which is why we use the encoding. Apply [Evans–Hubička–Nešetřil, Theorem 1.3](https://arxiv.org/pdf/1705.02379#page=4) on Ramsey expansions by all linear orders of free-amalgamation classes with functions. The encoded class admits every auxiliary ordering: decoding a bit under that order still supplies a legal directed diagram. Restriction, union by free amalgamation over a closed overlap, and further closed restriction of that union have their literal meanings in the encoding.

For a lifted group as in §3 consider the equivalence \(\sim\) of diagrams on a common shape given by equivalence of their enumerated tuples under the group. By homogeneity of the lift it is well-defined. It is hereditary on closed subshapes and has extension: given an equivalent image of a subdiagram, extend it over any prescribed larger input by a witnessing group element. The output has the very same shape since sorts and projection are preserved, and the enumeration is auxiliary. Conversely these orbit relations determine a closed group because every finite tuple extends to a finite closed tuple. A diagram on a fixed shape is determined by the subdiagrams on closed subsets of size at most \(d=4\), since a pair together with its parents uses at most four points.

### 4.1. Terminal tables and decorated inverses

A global table acts on every finite diagram preserving its shape and commuting with all closed restrictions. It is admissible if it sends every diagram to an equivalent one. These tables form a finite monoid: it suffices to specify the maps on the shapes up to size \(d\). Pick an admissible idempotent \(P_0\) minimizing the sum of its image cardinalities on those small shapes. Call its fixed diagrams core diagrams. They are closed under restriction, and
\[
 D\sim D'\quad\Longleftrightarrow\quad P_0D\sim P_0D'.
\]
Every admissible global table on the core is bijective on every shape. Otherwise it fails injectivity on a small subshape distinguishing two colliding inputs, and a positive power, chosen idempotent on all the finitely many small shape spaces, is idempotent everywhere and remains noninjective there. Postcomposing \(P_0\) by this power contradicts minimality. No amalgamation property is assumed for core diagrams.

Use an ordered alphabet with at most \(d\) marks and ordinary tags, at least one ordinary tag in each gap between marks and at both ends, or at least one if there are no marks. Decorate each chain by a nondecreasing word, each mark occurring at most once, with **no** consistency requirement between the word and projection. A decorated table acts on all core diagrams on every shape with every such word, preserving the shape and word, and commuting with closed restriction. Again admissibility means that outputs are core and equivalent to inputs.

Every admissible decorated table is invertible. Otherwise there is a small closed shape \(S\) of size at most \(d\) and a word \(u\) on it with a noninjective operation. On a large finite pure shape \(W\), for each ordered copy of \(S\) choose a word extending \(u\) there; fill unused positions with ordinary tags. Compose all these operations in any fixed order. More precisely on **every** closed subshape of \(W\) use the same list of words restricted to it, acting on all core diagrams on that subshape. These operations commute on nested subshapes. On each copy of \(S\) the resulting operation is noninjective, since it is a composition of self-maps of a finite set with at least one noninjective factor.

Color each copy of each small pure shape by its resulting complete operation. By the Ramsey property of the **pure shapes**, for arbitrarily large \(n\) we may choose \(W\) beforehand so that a subshape containing copies of all shapes of size at most \(n\) has a constant operation per small shape. Indeed a finite target containing all such shapes exists by joint embedding; iterate Ramsey for the finitely many small shapes and their finite operation-color bounds. Pass to an unbounded subsequence with the same small operations. They define an admissible global table on the core: for any finite shape use its copy in one of these targets and act by the corresponding restricted composition, which is independent of the copy because the small output restrictions determine the entire diagram on its fixed shape. This contradicts terminality at \(S\). Inverses commute with restriction by taking preimages.

Only a bounded alphabet is needed to generate these operations. Retain as base all marks and the first ordinary tag in each gap. Process sets \(Z\) of at most \(d\) other ordinary tags in increasing cardinality and then increasing sum of tag indices, breaking ties arbitrarily. Restrict the current residual table to the base and \(Z\), pull it back by rounding each ordinary tag down to the nearest retained one in its gap, and compose its inverse on the left. This kills the residual on words whose nonbase tag set is \(Z\). Earlier sets stay fixed: rounding such an earlier set cannot cover \(Z\) by cardinality and monotonicity of the index sum, so its rounded nonbase set is a proper subset already fixed. All words on small shapes are eventually fixed, hence all operations are. This factors the original table into pullbacks of admissible tables on at most \(3d+1\) symbols. There are finitely many potential such tables, determined on the small shapes and words.

### 4.2. Coherent extensions on original inputs

Fix equivalent core diagrams \(A\sim A'\) on an arbitrary closed shape of anchors. There is a map \(F\) on all original (not necessarily core) extensions \(C\) of \(A\), with the anchor positions designated in their chains, such that \(F(C)\) is a core diagram of the same shape, equivalent to \(C\), restricting to \(A'\) on the anchors, and commuting with all closed restrictions that retain the anchors.

For the proof first take finitely many tests, jointly embedded in a finite original diagram over the common anchors by free amalgamation. Find an ordered Ramsey witness for a copy of this joint diagram monochromatic separately for embeddings of each of the tests, allowing as many colors as output diagrams on its shape. For each embedding of the anchor diagram into the witness choose once, by extension of \(\sim\), an equivalent image of the whole witness sending these anchors to \(A'\). Color a test embedding by the corresponding image on its positions under the choice for its anchor embedding. In the monochromatic copy nested tests have coherent images because they use the same anchor choice. Include designated anchor positions as part of which coloring is used. Compactness of the product of finite output choices yields coherent raw outputs on all tests. Finally apply \(P_0\) to the outputs; this fixes \(A'\) and commutes with closed restriction.

We will correct \(F\) by postcomposing admissible decorated tables chosen from the **original inputs**. The map will stay natural over the anchors, with equivalent core outputs. Its value on the anchors can change, as intended.

### 4.3. The two-index correction on closed subsets

Write \(B\) for the vertices of a raw extension \(C\) outside \(A\). For each closed \(I\subseteq A\) prove
\[
 I\cup B\text{ closed and }C|_{I\cup B}\text{ core}
       \quad\Longrightarrow\quad F(C)|_{I\cup B}=C|_{I\cup B}.
 \tag{1}
\]
Establish (1) successively for \(|I|=0,\ldots,d\). Within a fixed size, handle the different \(I\)'s separately. Write \(t=|I|\). For the current \(I\) first require that the raw extension \(C\) be a free amalgam, in the encoded language, of
\[
 E=C|_{A\cup Y},\qquad D=C|_{I\cup B}
       \quad\text{over }I\cup Y,
\]
where \(Y\subseteq B\), all the displayed subsets are closed and \(D\) is core. Establish the equality in (1) for these tests by increasing \(u=|Y|\) from 0 to \(d-t\).

At the current stage take any permitted raw template \(E=A\cup Y\) with \(I\cup Y\) closed and the diagram on this overlap core. Mark all points of \(I\cup Y\), and use the gaps of the entire template \(E\) as ordinary tags, in their natural order with the marks. For an arbitrary decorated core diagram \(D\), prescribe the identity unless all marks occur, their set is closed, and their full induced diagram agrees with the prescribed overlap. In the matching case freely amalgamate the raw \(E\) and the core \(D\) over that overlap, placing the ordinary labels in the indicated gaps. Apply the current \(F\) to this **raw** amalgam and restrict to the closed \(D\)-side.

This is an admissible decorated table. Restrictions keeping all marks work by naturality over the anchors and heredity of the raw free amalgam. A mismatch cannot become a match while the marks are retained, since a closed restriction containing a child also retains its parent. For a closed restriction dropping any marks, keep **all** the anchors on the input side of \(F\), and keep precisely the retained outsiders. Their union with the anchors is closed. If some marked anchor was dropped from the test, use (1) for the smaller closed subset of retained anchors, with the restricted core test side. If only special outsiders were dropped, the resulting diagram is a smaller-\(u\) test: intersect \(Y\) with the retained outsiders; the overlap with \(I\) is closed, and literal free amalgamation restricts to the same construction. Either way the restricted output is unchanged, as the table requires. This argument allows losing a parent together with its children; it never assumes arbitrary single-site deletions remain closed.

For each raw input \(C\) apply on its full current output the inverse tables for all choices of \(u\) outsiders \(Y\) with \(I\cup Y\) closed and its raw diagram core. Use the template \(C|_{A\cup Y}\), always on the **original** diagram. Use lexicographic order of the chosen positions; unmarked anchors receive the ordinary gap tag immediately before them, and ordinary outsiders use their actual gaps. These choices preserve naturality over the anchors: a factor losing a marked outsider restricts to identity, and the surviving factors keep their original templates, words by restriction, and relative order. Tests on previously treated anchor sets not containing \(I\) remain fixed, since they omit a mark.

Here is the simultaneous-correction check for the current anchor set. Suppose \(C\) is a test with special set \(Y_0\) of size at most \(u\) and core test side \(D=C|_{I\cup B}\). A factor indexed by \(Y\) of size \(u\) not contained in \(Y_0\) is the identity on **every** decorated core diagram: indeed the template \(C|_{A\cup Y}\) is itself the raw free amalgam of
\[
 C|_{A\cup(Y\cap Y_0)}
 \quad\text{and}\quad D|_{I\cup Y}
 \quad\text{over }I\cup(Y\cap Y_0).
\]
The indicated sets are closed by intersection and union of closed sets for a unary projection. Gluing this template to *any* matching core side \(D'\) over \(I\cup Y\) therefore equals the original raw amalgam of \(C|_{A\cup(Y\cap Y_0)}\) and \(D'\) over the smaller overlap \(I\cup(Y\cap Y_0)\), with the same order. This smaller-\(u\) test was already fixed. Hence earlier tests remain fixed, and on a current test of size exactly \(u\) only the factor \(Y=Y_0\) can be nontrivial. On the closed side \(D\) this factor is exactly the inverse of the table giving the current \(F(C)|_D\) from \(D\). It restores \(D\). This finishes the inner induction.

For arbitrary raw \(C\) satisfying the hypothesis of (1), check the asserted equality on every closed subset \(J\subseteq I\cup B\) of size at most \(d\). Restrict the input to \(A\cup(J\setminus I)\), which is closed because \(J\) and \(A\) are closed. If \(J\cap I\) is smaller than \(I\), use the earlier anchor stage; otherwise \(Y=J\setminus I\) has size at most \(d-t\), the entire restricted test side is \(J\), and the input is trivially free outside \(Y\). The proved stage applies. This proves (1).

At the original input \(A\) alone, all its closed subsets of size at most \(d\) are now fixed, hence the corrected output is \(A\). It began at \(A'\). Every correction on this fixed input is an admissible decorated-table move on core diagrams, generated by the bounded alphabet list of §4.1. Conversely all these moves relate equivalent diagrams. Thus the admissible sublist determines the whole equivalence on core diagrams. There are only finitely many choices of \(P_0\) and of this sublist, so the original equivalences are finite in number. This proves the claimed relative finiteness, and §3 now completes the theorem by the closed-group/reduct correspondence.

## Scope

The argument for preserving the partition is specific to the availability of arbitrarily many fresh parts and the unrestricted transversal tournament. The relative result in §4 assumes that the acting groups preserve the parent projection and both sorts. It does not by itself prove a statement about overgroups forgetting the projection. The preceding primitive-collapse step is essential for the one-sorted reduct assertion.

The [finite-part addendum](thomas-semigeneric-finite.md) treats the generic unrestricted orientation with any fixed finite number of parts, not the semigeneric parity class. These statements concern reduct finiteness and partition definability, not the EPPA or ample-generics problems cited above. Targeted searches did not locate the same reduct results; priority remains provisional.
