# Two completely uncrossed edges in every generalized twisted drawing

**Theorem.** Every generalized twisted drawing of \(K_n\), \(n\ge3\), has at least two distinct completely uncrossed edges. This answers the [Harborth–Mengersen 1992 question](https://arxiv.org/pdf/2410.09922#page=23) on the whole generalized twisted subclass, not on arbitrary crossing-maximizing drawings. The proof uses only necessity in §§1–2 of the companion [*Gap trees for all generalized twisted drawings*](generalized-twisted-gap-trees.md), not its converse realization or numerical checks. The convex and ordinary twisted cases were already clear; Aichholzer–Orthaber–Vogtenhuber explicitly discuss ordinary twisted, not all generalized twisted, in their paragraph before Open Problem 2. No implication for even-order Hamiltonian cycles is claimed.

Let \(m=n-1\), and take the gap permutation \(p_1,\ldots,p_m\) from the companion. For vertices \(i<j<k<\ell\), the nested pair \(i\ell,jk\) crosses precisely when the comparisons \(p_i<p_{k-1}\) and \(p_j<p_{\ell-1}\) agree, the separated pair \(ij,k\ell\) precisely when they disagree, and the alternating pair is never crossed. Its reduced ordered separable tree has no two adjacent nonleaf children at any node. Complementing all values or reversing the order of the entries preserves that tree property.

## 1. A sufficient interval certificate

Call a gap interval \([a,b]\) **low-protected** if all of the following hold:
* \(p_b\) is less than every entry strictly before \(a\), and \(p_a\) less than every entry strictly after \(b\).
* When the prefix before \(a\) is nonempty, its minimum is at \(a-1\); when the suffix after \(b\) is nonempty, its minimum is at \(b+1\).
* All entries strictly between \(a,b\) are above both \(p_a,p_b\), or all are below both. This condition is vacuous if there is no intervening entry.

The edge \((a,b+1)\) is then uncrossed. Here are all possible relative positions of a disjoint edge \((h,k)\):
1. If \(h<a<b+1<k\), nested crossing would require \(p_h<p_b\) and \(p_a<p_{k-1}\) to agree. The former is false, the latter true.
2. If \(a<h<k<b+1\), nested crossing would require \(p_a<p_{k-1}\) and \(p_h<p_b\) to agree. The interior condition makes them opposite.
3. If \(b+1<h<k\), a separated crossing would require \(p_a<p_{h-1}\) and \(p_{b+1}<p_{k-1}\) to disagree. The suffix conditions make both true.
4. If \(h<k<a\), a separated crossing would require \(p_h<p_{a-1}\) and \(p_k<p_b\) to disagree. The prefix conditions make both false.

The remaining disjoint layout is alternating. Edges sharing an endpoint never cross. The analogous **high-protected** certificate reverses every value inequality (including changing the exterior minima to maxima); it works by complementing the gap permutation, which preserves its entire crossing pattern. Index reversal also preserves the low-protected condition, with prefix and suffix interchanged and endpoints exchanged.

## 2. The breakpoint lemma

In the permutation on the leaves of a negative (skew-sum) node, there is an index \(b\) such that its value is a left-to-right record minimum, and either it is the last leaf or the next entry is a minimum of its entire remaining suffix. Prove this by induction on the subtree size, writing the negative node's child blocks from left to right; all values in a later child are smaller.

If the last child is a leaf, take it. Otherwise the last child \(P\) is a positive (direct-sum) node and its immediately preceding sibling is a single leaf by the nonleaf-adjacency restriction. If the first child of \(P\) is a leaf, take that preceding sibling: descending order of the negative node's children makes it a record minimum, and the first leaf of the positive block \(P\) is the minimum of the rest. Otherwise the first child \(Q\) of \(P\) is a smaller negative node. Recurse in \(Q\). The selected entry is still a prefix record in the original negative node, because all earlier blocks are larger than all of \(P\), and \(Q\) begins \(P\). If the selected entry is not the last of \(Q\), its next suffix minimum within \(Q\) remains the minimum of the full suffix, because all later children of \(P\) are larger. If it is the last of \(Q\), the next child of \(P\) exists and is a single leaf, which is the minimum of the entire remaining suffix. The induction is complete.

## 3. Finding two distinct certificates

Every such permutation has a low-protected interval. For a single leaf use its whole interval. If the root is negative, reverse its index order and then reverse the interval obtained below; the new root is positive, and the two exterior roles just swap. Thus treat a positive root, whose child blocks increase in value. We induct on the number of leaves.

* If its first child \(C\) is nonleaf, an interval obtained inductively inside \(C\) remains protected. All entries after \(C\) are larger, so exterior inequalities still hold. If the interval reaches the last leaf of \(C\), the following child is a single leaf and is the minimum of the full exterior suffix; if it ends earlier, its existing local suffix minimum stays valid. The prefix and interior conditions are unchanged.
* If its first two children are leaves, take \([1,1]\); its value is the global minimum and the second leaf is the minimum of the suffix.
* Otherwise the first child is a leaf and the second child \(S\) is negative. Take \(b\) given by §2 in \(S\), and use \([1,b]\). The first gap value is the global minimum. Every gap strictly inside \([1,b]\) belongs to the prefix preceding the chosen record in \(S\), so is above both endpoints. If the certificate's suffix in \(S\) is nonempty, its first entry is the minimum of the full suffix as all later blocks are larger. If the certificate is last in \(S\) and any later child exists, the next child is a single leaf and again its value is the full suffix minimum. This exhausts the possibilities.

By value complement, the construction gives a high-protected interval too. We may treat the original root as positive by taking the value complement if needed, since that does not change crossings. If some low and high intervals are identical, both exterior parts must be empty (their strict inequalities on any exterior point would be contradictory). Such an interval is \([1,m]\). The displayed positive-root construction can select the full interval only in the third case with exactly two root children, the first a leaf and the last nonleaf. In that case run the high construction by value complement followed by index reversal: its positive-root first child is the original last child, nonleaf, so its output remains entirely within that child and is proper. Thus we obtain two distinct certified edges, as asserted. For \(n=3\) this also follows directly from absence of disjoint pairs.
