# Exactly twelve reducts of the marked two-level binary branching leaf product

16 December 2026. Research draft; the priority search below does not settle novelty. This is an exact nonfree case of Thomas's conjecture, not the general conjecture. Unlike the free-fibre examples, two proper closed supergroups genuinely destroy the marked block partition.

## Statement and imported results

Let (L,C) be the countable homogeneous binary branching leaf structure, the Fraïssé limit of leaf structures of finite binary rooted trees. Write C(x;y,z) if x is the outgroup. On M=I×X take copies of this structure on both I and X. Name E for equality of row index, a ternary copy of C_X inside each row only, and the pullback of C_I along the projection to I. The pullback keeps all index-repetition cases of C_I. These are the original relations. M is homogeneous: extend the quotient isomorphism first, then independently extend each within-row isomorphism. Its automorphism group H₀ is the independent local product Aut(C_X)^I semidirect the pure index group Aut(C_I).

There are exactly **12** parameter-free first-order reducts up to first-order interdefinability. Nine preserve E: every independent wreath product L₀^I ⋊ P with L₀ and P chosen independently from Aut(C), Aut(Q) and full Sym on the corresponding copy of L. Here Q(xy;zw) is the tree quartet relation. The remaining three are Aut(Ĉ), Aut(Q̂) and full Sym(M), where Ĉ is the flattened rooted tree relation and Q̂ its quartet relation.

We use [Bodirsky–Jonsson–Van Pham, *The Reducts of the Homogeneous Binary Branching C-relation*, JSL 81 (2016), DOI 10.1017/jsl.2016.37](https://doi.org/10.1017/jsl.2016.37), [arXiv:1408.2554v2](https://arxiv.org/pdf/1408.2554v2). Lemma 11 characterizes the countable binary branching C-structure by C1–C8, Lemma 14 gives homogeneity of Q, and Theorem 28 gives the three closed overgroups of Aut(C). Their Theorem 20 is the exact [Adeleke–Neumann, Note 7.1](https://doi.org/10.1112/jlms/53.2.209) case: a primitive permutation group with a 2-transitive proper Jordan set is highly transitive or preserves a C- or D-relation. The C and D alternatives give C6 and D5, respectively, as used in the proof of their Theorem 28. Only C1–C4, C6 or D1–D5 are used for the unknown invariant. We do **not** assume that it is binary, or that restricting it to an old row remains proper.

## 1. Flattening

On a distinct triple in one row, Ĉ is C_X. When exactly two points share a row, the other is outgroup. When all rows are distinct, use C_I. With repeated leaves, Ĉ(a;b,b) iff a≠b; the other repetition positions give false. Each finite induced structure is a binary rooted leaf tree: make the finite index tree and graft the finite within-row trees at its leaves. Thus Ĉ satisfies C1–C4 and C8. For C5 (an exterior outgroup relative to any specified pair), choose a fresh index exterior to both indices, possible in C_I by a finite tree extension. For C6 (given distinct a,b find c≠b with Ĉ(a;b,c)), use a different c from b's row if rows differ; otherwise use the local C6. For C7, write Ĉ(c;a,b), seek e with Ĉ(c;e,b) and Ĉ(e;a,b). If all leaves lie in one row, apply local C7. If a,b are in the same row and c outside, choose e as a local outgroup to a,b, possibly a=b; all comparisons to c hold automatically. In the remaining case the three rows are distinct; index C7 gives the required fresh index. Thus (M,Ĉ) is isomorphic to (L,C) by Lemma 11. Define Q̂ by the usual formula
```
Q̂(ab;cd) iff (Ĉ(c;a,b) and Ĉ(d;a,b)) or (Ĉ(a;c,d) and Ĉ(b;c,d)).
```
For four distinct points exactly one of the three splits holds. Both flat relations are invariant under H₀.

## 2. The nine groups preserving E

Let H≥H₀ be closed and preserve E. Define L₀ by the elements supported in any specified row, using the common X coordinate identification. This is closed, uniform by the pure old index group, and contains Aut(C_X). Theorem 28 leaves the three stated choices. Then L₀^I≤H by closure, and the local coordinate map of every h∈H normalizes L₀ by conjugation of supported subgroups between rows.

Every one of the three local groups is self-normalizing. For Aut(C), a normalizer permutes its three orbits of ordered injective triples (outgroup position) and commutes with the full S₃ coordinate action on that set, whose centralizer is trivial. So it preserves C. For Aut(Q), its three orbits of ordered injective quartets are the three splits by Lemma 14; the coordinate S₄ action on them surjects onto S₃, again with trivial centralizer. So it preserves Q. The equality/repetition relations are purely determined by the equality pattern and indicated paired positions. Sym is trivially self-normalizing. It follows that every label is in L₀, and can be cancelled by a member of L₀^I. Thus H=L₀^I⋊P for its pure index projection P, closed because the pure index embedding Sym(I)→Sym(M) is continuous. The three choices for P follow from Theorem 28. Conversely all nine such groups are closed and distinct.

## 3. Jordan reduces a group destroying E to a flat invariant

An H₀-invariant equivalence is equality, E or universal: within a row local 2-transitivity gives equality or all joined; a cross-row pair uses independent local transitivity to join its two rows and old index primitivity to join all rows. Hence an E-destroying H is primitive. Each old row is a 2-transitive proper Jordan set for H, since its pointwise outside stabilizer contains its independently supported old local group and the complement is infinite. Apply Theorem 20 above. If H is highly transitive, closedness gives Sym. Otherwise it preserves some proper C' or D'. We show that either E is invariant after all, or H preserves the corresponding flat relation.

### 3a. The C' alternative

On any triple, the two close leaves of Ĉ can be exchanged by old automorphisms fixing the third: this is a local exchange for a triple in one row or with two in one row, and a quotient exchange for a transversal. With C1 and C2, this rules out either of those two positions as C'-outgroup. Thus on distinct leaves C' is a subset of Ĉ, chosen by three Boolean flags I, M, T: wholly internal, mixed (2+1), and transversal. Uniformity follows from the local and quotient homogeneity and independent supports.

C6 requires at least one flag. I implies M by splitting C'(a;b,c) inside a row with w exterior: C3 gives C'(a;w,c) or C'(w;b,c), but the former has the wrong outgroup. T implies M by splitting C'(a;b,c) on a transversal with w≠c in the row of c: C3 gives C'(a;w,c) or C'(w;b,c), and now the latter has the wrong outgroup. Hence M holds.

If I=T=1, H preserves Ĉ. Otherwise put U(x,y,z) for pairwise distinct leaves with no C'-outgroup. If I=0,T=1, U means three in the same row; E(x,y), for distinct x,y, is existence of z with U. If I=1,T=0, U means transversal; E(x,y) is the absence of such z. If I=T=0, U means all in one row or all in distinct rows. Then E(x,y) iff U(x,z,w) and U(y,z,w) agree for every distinct z,w outside {x,y}: same-row elements obey this, whereas if x,y have different rows, choose z,w in the row of x. Thus every nonflat alternative preserves E.

### 3b. The D' alternative

A wrong split of four distinct leaves is impossible. In the binary grafted finite rooted tree, exchange a cherry pair fixing the two other leaves. If some row has two or more leaves, choose the cherry within such a row and extend the exchange locally; otherwise choose a quotient cherry, lift its exchange and arrange the chosen representatives in the target rows. The cherry pair is a paired side in the correct Q̂ split, so the exchange permutes the two wrong splits. D1–D2 cannot permit both. Therefore D' is a subset of Q̂ on distinct leaves.

Up to D1 (swapping the pairs and within them), eight old orbit types of correct quartet suffice. A row count 4 or 1111 gives balance/caterpillar of the rooted quartet. A row count 31 gives one type: exterior paired with the local outgroup. Row count 22 has one type. For row count 211 call it out or in according as the doubled row is or is not the outgroup of the three quotient rows. In the in case the singleton on its side of the underlying quotient tree is determined, but may be exchanged in the displayed pair with the other singleton when naming the orbit. These are all orbit types of correct splits modulo D1, by the local and quotient finite-tree classification.

Type 31 is required by D5 on a,c from one row and b exterior: for D'(ab;cd), the witness d must lie in the row of a,c. Otherwise the incompatible correct split is ac;bd.

The following finite table forces all six nontransversal types, and equivalence of the two transversal flags. A nested pair denotes a rooted binary tree; blocks separated by slashes are its displayed old rows (each a clade). Every such labelled finite witness embeds into M by grafting. The indicated five labels give D'(ab;cd) and its D3 alternatives D'(eb;cd) or D'(ab;ce). The last two columns show their Q̂ types, with – meaning the wrong split. All entries can be verified directly from the displayed trees by taking youngest common ancestors, or by the Q̂ formula in §1.

| Source | Tree | Rows | (a,b,c,d;e) | First target | Second target |
| --- | --- | --- | --- | --- | --- |
| 31 | (0,(1,(2,(3,4)))) | 0/1234 | (0,2,3,4;1) | 4 caterpillar | – |
| 31 | (0,((1,2),(3,4))) | 0/1234 | (0,1,3,4;2) | 4 balanced | – |
| 31 | (0,(1,(2,(3,4)))) | 0/1/234 | (2,0,3,4;1) | 211 in | – |
| 31 | ((0,1),(2,(3,4))) | 0/1/234 | (2,0,3,4;1) | 211 out | – |
| 31 | ((0,1),(2,(3,4))) | 01/234 | (2,0,3,4;1) | 22 | – |
| 1111 caterpillar | (0,((1,2),(3,4))) | 0/1/2/3/4 | (0,1,3,4;2) | 1111 balanced | – |
| 1111 balanced | (0,((1,2),(3,4))) | 0/1/2/3/4 | (1,2,3,4;0) | 1111 caterpillar | 1111 caterpillar |

If the transversal flag is present, H preserves Q̂. If it is missing, E(x,y) for distinct x,y is exactly the statement that every distinct z,w outside {x,y} gives *some* D'-split on the quartet {x,y,z,w}. Indeed any quartet with a repeated row has its correct split, while two distinct rows of x,y extend to a transversal. Therefore the nonflat alternative preserves E.

## 4. A flat-quartet-preserving destroyer contains the whole flat rooted group

This is the device that actually classifies the E-destroying groups, rather than merely trapping them inside one known overgroup. From §3 every proper E-destroyer H preserves Q̂, since the C alternative preserves its definable quartet. A C-clan A has Ĉ(z;x,y) for all distinct x,y∈A and z∉A. A Q-side A has Q̂(xy;zt) for every distinct pair x,y∈A and distinct pair z,t∉A. Every old row is a C-clan and a Q-side. Every H-image of an old row is a Q-side.

Take an image A=h(B) of an old row B meeting at least two old rows; such an image exists since otherwise h and h⁻¹ would both send rows into rows and preserve E. Any two Q-sides have compatible cuts: if all four intersections of the two sides/complements are nonempty, one leaf from each gives two incompatible splits. Hence, if A meets a row R only partially, then it contains all other rows. Indeed A meets some other row so A∖R is nonempty, while A∩R and R∖A are nonempty; compatibility forces A∪R=M. Either this partial-row case holds or A is a union of rows.

We prove: for every finite F there is a pure old index translate A' of A containing F, and a marker z∉A' with Ĉ(z;x,y) for all distinct x,y∈F. In the partial-row case, send R to an index exterior to all rows of F, using transitivity and a fresh finite-tree outgroup extension; choose z in the nonempty complement of A' inside that row.

In the other case A corresponds to a Q-side S on I. One of the two pieces S,I∖S is a C-clan on I. For an explicit proof, if S is not a clan, choose a,a'∈S,b∉S with C(b;a,a') false. For all b'∉S distinct from b, Q(aa';bb') then implies C(a;bb') and C(a';bb') by the quartet formula. For any other a''∈S, Q(aa'';bb') either gives C(a'';bb') directly or gives C(b';aa''). In the latter case C3 splitting C(a;bb') by a'' gives C(a'';bb') because C(a;a''b') would conflict with C(b';aa''). Thus for every x∈S, all of I∖S lies in the same rooted class for the equivalence y=z or C(x;y,z) on I∖{x}; it is an equivalence because y,z are in the same other-side branch at one common ancestor of x in each finite binary tree. This makes I∖S a clan. The complement of A is nonempty, as an automorphic image of a proper row, and in this union case the complement of S is nonempty too.

If S is a clan, take two indices from S (it meets two rows). In the finite quotient tree of rows of F, choose two leaves from opposite root sides, padding with additional indices if fewer than two. Use pure old 2-transitivity to send the chosen two indices to that pair. Every other leaf of the finite quotient tree is not an outgroup to that pair, so the transported clan contains the whole finite set of rows. Any exterior marker works. If instead I∖S is a clan, choose s∉S and t∈S. Send s to a fresh index s' exterior to the rows of F together with a further chosen t', and send t to t' by old 2-transitivity. No row i of F can lie in the transported complement clan because C(s';t',i) conflicts with C(t';s',i). Therefore its corresponding A' contains F, and any z from row s' is an exterior outgroup marker, as required.

Now take any finite partial isomorphism of Ĉ and let F contain its source and target. Write A'=h'(B) with h'∈H, and let z be the marker just constructed. For distinct x,y,u∈F, the quartet formula gives
```
Ĉ(x;y,u) iff Q̂(zx;yu).
```
Indeed all the members of F are on the inner side of z, and C2 excludes the other disjunct. Pulling back by h', the point h'⁻¹(z) is exterior to B, so on that row the anchored quartet similarly equals its original local C. Consequently the pullback of the finite partial map is a local C-isomorphism, including all equality cases. Extend it to the supported old local group and conjugate by h'. This realizes the partial map in H. By closedness, H contains Aut(Ĉ), and Theorem 28 now implies that H is Aut(Ĉ), Aut(Q̂), or Sym. All three really destroy E: Aut(Ĉ) is 2-transitive on M, and each contains it. They are distinct by the single-level theorem.

The homogeneous finite relational structure M is ω-categorical. The standard invariant-relation/closed-group correspondence gives the claimed number of reducts and their parameter-free descriptions. No lexicographic product reduct theorem is used as an input.

## Priority boundary

The cited leaf-structure paper classifies the unmarked (L,C) and (L,Q), not the enhancement with a named partition into leaf-structure fibres. The flattened object alone is precisely its published case; the finite mixed-orbit propagations, primitive overgroup lift, and full 12-group interval are the extra claims. The searches “reducts lexicographic C-relation homogeneous tree,” “binary branching C wreath product reducts,” and “Thomas reducts leaf structure named equivalence blocks” returned the cited single-level classification and semilinear-tree work, not this product classification. This is provisional priority, not a literature nonexistence claim.
