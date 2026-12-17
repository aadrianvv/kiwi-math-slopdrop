# Plane Hamiltonian cycles in all generalized twisted drawings

**Theorem.** Every generalized twisted simple drawing of \(K_n\), \(n\ge3\), contains a crossing-free Hamiltonian cycle. In the even case one can remove a vertex, take the standard odd angle-star cycle on the rest, and insert the removed vertex by subdividing a single edge. This answers the conjecture after [Aichholzer–García–Tejel–Vogtenhuber–Weinberger, Theorem 1.5](https://pmc.ncbi.nlm.nih.gov/articles/PMC10771619/pdf/#page=9) (SoCG 2022; journal 2024), which already proves the odd case and a Hamiltonian path in the even case. It is an unrestricted result **within the generalized twisted class**, not a solution of Rafla's conjecture for all simple complete drawings. [Aichholzer–Orthaber–Vogtenhuber, discussion preceding Open Problem 2](https://arxiv.org/pdf/2410.09922#page=24) still treats this Hamiltonicity question as a consequence that would follow from their stronger crossing-maximal degree-2-separability question. We do not use or prove degree-2-separability.

We use only the necessary parts of the gap-tree companion (§§1–2 of [*Gap trees for all generalized twisted drawings*](generalized-twisted-gap-trees.md)). In the angular list of the vertices, the gap permutation \(p_1,\ldots,p_{n-1}\) is separable and every internal node of its canonical signed tree has no adjacent nonleaf children. Its signs are positive for direct sums and negative for skew sums, alternating on internal parent-child links. For \(i<j<k<\ell\), the alternating pair cannot cross; the nested pair \(i\ell,jk\) crosses if the comparisons \(p_i<p_{k-1}\), \(p_j<p_{\ell-1}\) agree; and the separated pair \(ij,k\ell\) crosses if they disagree. This rule is invariant under simultaneous reversal of the angular list and the gap permutation (which reverses both comparisons and interchanges them). The tree condition is unchanged by reversal.

## 1. Which two spokes to insert

Let \(n=2m\) with \(m\ge2\). Let \(a\) be the index of the global minimum gap entry. After reversing the lists if necessary suppose \(a\le m\), and remove vertex \(a\) (not the gap). On the remaining \(2m-1\) vertices take the standard angle-star cycle \(C\) with step \(m-1\) modulo \(2m-1\) in their cyclic angular order. The step is coprime to \(2m-1\). Every two disjoint edges of \(C\) have alternating angular endpoints: each of the two arcs determined by one edge contains at most \(m-1\) vertices off that edge, so two vertices wholly in one arc have circular index separation at most \(m-2\), smaller than the separation of any star edge. Thus \(C\) is plane, as in the original odd-order proof.

Choose \(b\) in \([a+1,m+1]\), put \(c=b+m-1\), and replace the edge \(bc\) of \(C\) by \(ba,ac\). The edge \(bc\) is present because both endpoints are after the omitted vertex and their difference is \(m-1\). The two new edges are individually disjoint from all edges of \(C\) except at common endpoints provided that
\[
\begin{split}
 &p_{b-1}<\min_{h<a}p_h,                                      \tag{1}\\
 &p_b<\min_{j\ge b+m-1}p_j,                                   \tag{2}\\
 &p_{b+m-2}<\min_{a<h\le b-1}p_h.                              \tag{3}
\end{split}
\]
An empty minimum is \(+\infty\), and all subscripts are gap positions in \([1,2m-1]\).

Here is the full position check. For any star edge \(hk\) with \(h<k\), the difference of the linear indices **after** deletion is \(m-1\) or \(m\); in the original labels it is \(k-h\) if both endpoints are on the same side of \(a\), and \(k-h-1\) otherwise.

* For \(ab\), there is no disjoint star edge wholly before \(a\), since \(a\le m\), and none strictly inside \((a,b)\), since \(b-a\le m\). A star edge \(hk\) after \(b\) has \(k-1\ge b+m-1\), so the two separated comparisons \(p_a<p_{h-1}\) and \(p_b<p_{k-1}\) are both true by the global minimum and (2). For an outer star edge \(h<a<b<k\), the nested comparisons \(p_h<p_{b-1}\) and \(p_a<p_{k-1}\) are false and true by (1). Every other disjoint layout alternates.
* For \(ac\), again no star edge is wholly before \(a\). None is wholly after \(c\), since \(c\ge a+m\). An outer star edge \(h<a<c<k\) is impossible: \(k-h-1\ge m+1\). Thus the only nonalternating risk is an inner edge \(a<h<k<c\). Since \(k-h\ge m-1\), we have \(h\le c-m=b-1\). The nested comparisons \(p_a<p_{k-1}\), \(p_h<p_{c-1}\) differ by global minimality and (3), using \(c-1=b+m-2\).

The two new spokes share vertex \(a\) and hence cannot cross each other. This proves the reduction to (1)–(3).

## 2. An interval selection lemma in a separable tree

In any separable permutation block \([L,R]\) of length at least \(d+1\), for any integer \(d\ge0\), there exists \(b\) with \(L\le b\le b+d\le R\) such that
\[
        p_{b+d}<\min_{L\le h<b}p_h,\qquad
        p_b<\min_{b+d<j\le R}p_j .                             \tag{4}
\]
For a leaf this is immediate. At a positive node, if its first child has at least \(d+1\) leaves, use induction in that child: there is no added prefix, and the appended suffix blocks only have larger values. Otherwise take \(b=L\); its prefix is empty and all positions after \(b+d\) lie in later children with larger values. At a negative node use the last child if it has at least \(d+1\) leaves, as the preceding blocks only have larger values. Otherwise take \(b=R-d\); its suffix is empty and all positions before \(b\) are in earlier children with larger values. This proves (4). The lemma itself needs no adjacency restriction.

## 3. The interval around the minimal gap

The default \(b=a+1\) satisfies (1) by global minimality and (3) vacuously. If it satisfies (2), finish. Otherwise some gap position \(j\ge a+m\) has \(p_j<p_{a+1}\).

Follow the canonical tree branch to gap leaf \(a\). At every positive node the chosen child is the first; at every negative node it is the last. Since \(a+1\) exists, there is a lowest ancestor with unused children to the right of this branch. It is positive. If its branch child is nonleaf, the immediately following sibling has to be a leaf by the nonleaf-adjacency restriction. That leaf is \(a+1\): there is no unused child to the right at any lower node. It is a suffix minimum, because all later siblings there, and all right siblings at every higher ancestor, have larger values than it (right siblings on the minimum branch occur only at positive nodes). This contradicts failure of (2).

Therefore the branch child at this lowest positive ancestor is the leaf \(a\) itself. Let \(S\) be its following child, whose first leaf is \(a+1\). Every leaf strictly before \(a\) is larger than every leaf of \(S\): such earlier leaves lie in prior siblings at negative ancestors of this positive node. Every leaf after \(S\) is likewise larger than every leaf of \(S\): these are later siblings of this node's children or at positive higher ancestors. Consequently the gap \(j\ge a+m\) witnessing failure belongs to \(S\), so \(S\) has at least \(m\) leaves.

Apply (4) to \(S\) with \(d=m-2\). Its chosen \(b\) satisfies \(a+1\le b\le m+1\), the last bound since \(b+d\le2m-1\). If \(b=a+1\), the predecessor in (1) is the global minimum; otherwise \(p_{b-1}\in S\), and all entries before \(a\) are larger. The first inequality of (4) is exactly (3) since \(S\) starts at \(a+1\). The second gives (2) inside \(S\), and every gap after \(S\) is already larger. Thus (1)–(3) hold, completing the insertion and the even theorem. Together with the known odd case this covers all \(n\ge3\).

**Priority/scope.** Targeted source and direct Cinna code searches for generalized twisted even Hamiltonicity, the Aichholzer–García–Tejel–Vogtenhuber–Weinberger question, and Rafla did not locate an earlier exact resolution. The published degree-2-separability implication is credited but not invoked. In particular the proof is not the more restrictive attempt to insert using a completely uncrossed spoke: on the admissible signature \(p=(1,3,2,4,6,5,7)\) at \(n=8\), none of the four globally uncrossed edges can be used as an insertion spoke into the corresponding odd star cycle. Here “crossing-free” permits crossings with other edges not in the chosen cycle, as in the original question.
