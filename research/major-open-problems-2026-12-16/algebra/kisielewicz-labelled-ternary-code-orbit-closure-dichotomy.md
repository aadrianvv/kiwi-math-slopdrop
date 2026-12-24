# Exact orbit closure and relation-group dichotomy over labelled four-point blocks

This subsumes the ternary-translation-code companion to the [Kisielewicz BCC17.14 counterfamily](kisielewicz-orbit-closed-nonrelation-infinite-family.md). Let \(B_1,\ldots,B_m\) be disjoint labelled four-point sets, \(m\ge1\), and let \(K\) be any permutation group
\[
V_4^m\ \le\ K\ \le\ S_4^m
\]
in this action, with each block fixed setwise. We classify both its orbit closure \(K^*\) on subsets and when that closure is the automorphism group of one hypergraph.

Label the three complementary pairs of two-sets in each block by \(\mathbb F_3\). The local label action is \(S_4/V_4=\operatorname{AGL}_1(\mathbb F_3)\), acting by \(x\mapsto\epsilon x+a\). The kernel \(V_4\) is transitive on the two sets of any one pair label and on all sets of each size \(0,1,3,4\) (identify the block with \(\mathbb F_2^2\) and use translations). Consequently, for any ordered size profile of a subset, its \(K\)-orbit is specified by the orbit of its labels on the blocks of size two. We call these blocks active.

## 1. Normal form and the diagonal sign stabilizer

Write the image of \(K\) in \(\operatorname{AGL}_1(\mathbb F_3)^m\) as \(\overline K\). Its translation kernel is a ternary linear code \(C\le\mathbb F_3^m\), and its sign projection is \(H\le\{1,-1\}^m\). Each sign in \(H\) preserves \(C\), by conjugating translations. For \(h\in H\), the translations paired with \(h\) constitute a unique coset \(a_h+C\). In \(\mathbb F_3^m/C\) the coset function satisfies \(\bar a_{gh}=\bar a_g+g\bar a_h\). Averaging over the sign group is legal since \(|H|\) is a power of \(2\). If \(\bar b=|H|^{-1}\sum_h\bar a_h\), then summing the cocycle identity gives \(\bar a_g=\bar b-g\bar b\). A local translation of the label origin by \(b\) therefore puts the image in the form
\[
\overline K=C\rtimes H.
\tag{1}
\]
The re-labelling is realized by a permutation of the four points in each block, so it does not affect representability.

Put \(D=C^\perp\) under the ordinary ternary dot product. A coordinate \(i\) is *free* if \(v_i=0\) for all \(v\in D\), equivalently \(e_i\in C\). On the nonfree coordinates, make a graph by connecting any two coordinates in the support of one inclusion-minimal nonzero dual word. Denote its connected components by \(\mathcal B\). The minimal-support words span \(D\): for a nonminimal word, subtract a multiple of a strictly smaller supported word to cancel a common coordinate, and induct on support size. The dual words supported in a minimal support form a line, since two independent words there could cancel a coordinate nontrivially. These facts imply that:
- both \(D\) and \(C\) split along the components \(\mathcal B\) and free coordinates, and \(Q=\mathbb F_3^m/C\) is the direct sum of the nonzero spaces \(Q_B=\mathbb F_3^B/(C\cap\mathbb F_3^B)\), \(B\in\mathcal B\);
- the diagonal signs preserving \(C\) are exactly the signs constant on each \(B\in\mathcal B\), arbitrary on free coordinates. Indeed preserving \(C\) implies preserving \(D\); within each minimal support the one-dimensional line is multiplied by one sign, hence all its coordinates have that sign. Conversely componentwise scalar signs preserve the split \(D\) and hence \(C\).

In particular \(H\) acts on \(Q\) by scalar sign on each \(Q_B\). Let \(\widetilde H\) be the group of componentwise scalar signs with the same image on \(\mathcal B\) as \(H\), with arbitrary signs at all free coordinates.

## 2. Orbit closure

In the normalized coordinates (1), the image of the orbit closure is exactly
\[
\boxed{\ \overline{K^*}=C\rtimes\widetilde H.\ }
\tag{2}
\]
The singleton orbits force any orbit-closure member to preserve each block setwise. On the all-active subsets the label image of the orbit of the zero vector is \(C\). Thus an affine diagonal candidate \(\sigma(x)=Ex+a\) must have \(a\in C\) and \(EC=C\). For each \(B\in\mathcal B\) choose a nonzero vector \(\xi_B\in Q_B\) and combine them to \(\xi\in Q\); use \(\xi=0\) if \(Q=0\). All vectors of labels are actually realized in the all-active layer. The \(K\)-orbit over \(\xi\) projects to \(H\xi\) in \(Q\). Since signs \(+1\) and \(-1\) act differently on every nonzero \(\xi_B\), \(E\xi\in H\xi\) forces \(E\) to have the component signs of some element of \(H\). If \(Q=0\) this restriction is empty, as it should be.

Conversely after removing such an element of \(H\) and a translation in \(C\), a candidate in (2) only flips free coordinates. For any subset and any free coordinate that is active, its flip can be reproduced at that particular label by a translation in the coordinate line \(\mathbb F_3 e_i\subseteq C\). On other active coordinates take zero translation; on inactive blocks the independent \(V_4\)'s match actual subsets of the same size. Hence all subset orbits are preserved. This proves (2), including the all-free case \(C=\mathbb F_3^m\) where the closure is \(S_4^m\).

## 3. Exact binary representability

The closure in (2) is a relation group **except** when \(D\) is one-dimensional of full support and \(H\) has trivial sign projection on that sole component. In the exceptional case it is exactly the previously constructed zero-sum example up to changing each local label by a sign. Consequently the original \(K\) is \(2\)-representable exactly when \(K=K^*\) and the exception does not occur.

To prove the positive statement for \(m\ge2\), start a single hypergraph with the within-block two-sets and with the flag of whole-block unions \(B_1\cup\cdots\cup B_j\), \(1\le j<m\). No other two-sets or other whole-block unions will be used. The two-set layer recovers the block system and the flag, whose elements have distinct cardinalities, fixes each labelled block. For each proper minimal dual support \(J\), select one nonzero \(v^J\in D\) on \(J\). Include as hyperedges all sets active precisely on \(J\), of size \(1\) on every other block, and with
\[
\sum_{i\in J}v^J_i x_i=0.
\tag{3}
\]
These sets have size \(m+|J|\ge3\); they are neither whole-block unions nor all-active. Distinct supports give distinct ordered size profiles. After recovering the labelled blocks, an automorphism must preserve each test (3). In label coordinates this means \(a\cdot v^J=0\) and that the linear form \(x\mapsto v^J\cdot Ex\) is proportional to \(v^J\cdot x\): evaluate at zero and compare the two kernels. Thus its sign is constant on \(J\).

If every minimal dual support is proper, these tests give \(a\in C\) and \(E\) scalar on every component, by the spanning argument. This situation includes \(D=0\), where there are no tests. In the still unused all-active layer, include exactly the sets whose quotient labels belong to \(H\xi\), with \(\xi\) as in Section 2. This forces \(E\xi\in H\xi\), and thus exactly (2). All the tests are preserved by (2), so the hypergraph realizes the closure. If \(\dim D\ge2\), there is a nonzero word vanishing at a coordinate (the kernel of any coordinate functional has positive dimension), so full support is not minimal; the only case not yet treated has \(\dim D=1\) and full support.

In that case \(Q=\mathbb F_3\) after identifying it using a full-support generator \(v\in D\). All signs preserving \(C\) are common signs across the blocks. If \(H\) contains the negative common sign, include only the all-active zero-syndrome class \(v\cdot x=0\), in addition to the labelled block markers. Its preservation forces \(a\in C\) and common signs, all of which are permitted. When \(m=1\) the same zero class among the pairs alone realizes this group; if \(m=1,D=0\), the empty hypergraph realizes \(S_4\). The marker domains, when used, are disjoint from the all-active layer because \(2m>2\) for \(m\ge2\), and a union of whole blocks never has an active block.

Finally, if \(D\) has full support and dimension one and \(H\) is trivial on \(Q\), each proper projection of \(C\) onto active coordinates is surjective (one inactive coordinate with nonzero coefficient absorbs the equation). On the all-active layer there are exactly three orbits, indexed by \(v\cdot x\). The overgroup of arbitrary translations and common signs has the same orbits on every other layer and induces the full affine \(S_3\) on these three orbits. Every binary coloring is fixed by a transposition of two same-colored orbits and hence by an extra symmetry, as in the main BCC example. Three colors suffice by marking the three syndromes separately on that layer, with the block markers above for \(m\ge2\); at \(m=1\) this is exactly the original Klein-four exception.

This is a classification under the specific hypothesis of labelled four-point blocks and inclusion of the full independent \(V_4^m\), not a classification with arbitrary block permutations or for general finite groups. The [Grech–Kisielewicz (2023), §4](https://link.springer.com/article/10.1007/s10801-022-01214-2) subdirect-sum formalism applies as context; their prior classification for subgroups of sums of regular actions is not a classification of these natural nonregular \(S_4\)-block actions.
