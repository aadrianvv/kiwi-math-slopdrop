# Exact orbit-closure and binary representability for labelled four-block ternary codes

This is a companion to the infinite-family answer to Kisielewicz's BCC17.14. Let \(B_1,\dots,B_m\) be disjoint labelled four-point blocks, \(m\ge1\); label the three complementary pairs of two-sets in each block by \(\mathbb F_3\). The action \(S_4\to S_3=\operatorname{AGL}_1(\mathbb F_3)\) on the labels has kernel \(V_4\), which is transitive on each label's two-sets and on all sets of each size \(0,1,3,4\). Given a ternary linear code \(C\le\mathbb F_3^m\), let \(G(C)\) be the permutations fixing each block setwise, acting on its pair labels by \(x_i\mapsto x_i+a_i\), with \(a\in C\). This is exactly a lift of \(C\) under \(A_4^m\to(A_4/V_4)^m\). Denote by \(G(C)^*\) the pointwise stabilizer of its subset orbits, and put \(D=C^\perp\).

**Theorem.**
1. The orbit closure \(G(C)^*\) consists exactly of the blockwise maps
   \[
   x_i\longmapsto \epsilon_i x_i+a_i,\qquad
   a\in C,\quad
   \epsilon_i=1\ \text{whenever some }v\in D\text{ has }v_i\ne0,
   \tag{1}
   \]
   with both signs allowed in every other coordinate. In particular \(G(C)\) is orbit closed exactly when \(\operatorname{supp}D=[m]\), where \(\operatorname{supp}D=\bigcup_{v\in D}\operatorname{supp}v\).
2. The closure \(G(C)^*\) is a relation group except exactly when \(D\) is one-dimensional and its generator has full support. In that case \(G(C)^*=G(C)\) is 3-representable but not 2-representable; independent label sign changes reduce it to the zero-sum code. Consequently \(G(C)\) itself is a relation group exactly when \(D\) has full support and is not one-dimensional.

Here the block permutations are not included in \(G(C)\). The equalities classify all subgroups of \(A_4^m\) that contain \(V_4^m\) in this permutation action.

## 1. Orbit closure

For a fixed ordered size profile \((|S\cap B_i|)_i\) of \(S\subseteq\bigsqcup_i B_i\), let \(J=\{i:|S\cap B_i|=2\}\) be its active coordinates. Its \(G(C)\)-orbit is specified by the coset of its active label vector in \(\mathbb F_3^J/\pi_J(C)\), where \(\pi_J\) is coordinate projection. Necessity follows by the translation action, and sufficiency follows by lifting any translation in \(\pi_J(C)\) to \(C\) and then matching the actual subsets with independent \(V_4\)'s. This includes the empty active set, whose quotient is trivial.

The singleton orbits first force each \(B_i\) setwise. On all-active subsets the condition becomes \((E-I)x+a\in C\) for every \(x\in\mathbb F_3^m\), where \(E=\operatorname{diag}(\epsilon_1,\ldots,\epsilon_m)\). Take \(x=0\) to get \(a\in C\). Varying one coordinate gives \(e_i\in C\) whenever \(\epsilon_i=-1\), equivalent to \(v_i=0\) for every \(v\in D\). Conversely these same conditions imply \((E-I)x+a\in C\) for all \(x\); projecting after filling in the unused coordinates by zeros shows preservation of every partial-active orbit as well. This proves (1).

## 2. Every proper dual circuit can be tested twice in binary

A *dual circuit support* means an inclusion-minimal support of a nonzero \(v\in D\). Choose one vector \(v^J\) for every such support \(J\). Its line is uniquely determined by \(J\): independent vectors supported on the same minimal \(J\) would admit a nonzero linear combination cancelling one coordinate, contradicting minimality. These chosen vectors span \(D\). In detail, if \(v\in D\) is not minimal, take \(u\in D\setminus\{0\}\) supported on a strict subset of \(\operatorname{supp}v\); subtract a multiple of \(u\) to cancel one of their common nonzero coordinates. Both \(u\) and the difference have smaller support than \(v\), so induction proves the span assertion. When \(\dim D\ge2\), some nonzero dual word vanishes in at least one coordinate, since any coordinate functional on \(D\) has nontrivial kernel. Hence full support cannot then be inclusion-minimal. The same conclusion holds when \(\dim D=1\) with non-full support, or \(\dim D=0\) with no circuit. Thus unless in the stated exceptional case, every dual circuit is proper.

Suppose \(m\ge2\) and every dual circuit \(J\) is proper. Define a single hypergraph \(R\) by including:
- every two-set lying within some \(B_i\), and no other two-set;
- the whole-block unions \(B_1\cup\cdots\cup B_j\), \(1\le j<m\);
- for each dual circuit \(J\), all subsets active precisely on \(J\), having size \(1\) on **every** inactive block, for which \(\sum_{i\in J}v_i^Jx_i=0\);
- for that same \(J\), all subsets active precisely on \(J\), having size \(3\) on **every** inactive block, for which \(\sum_{i\in J}v_i^Jx_i=1\).

The tests involve at least one active and one inactive block; their cardinality is at least \(m+|J|\ge3\), so they do not affect the two-set layer. The two-set graph recovers the block system. Among unions of whole blocks, the only hyperedges are the displayed flag; their sizes are distinct and therefore each flag element is fixed, forcing each block fixed setwise. Now every ordered size profile is preserved by a symmetry; in particular each of the two tester domains for each \(J\) is preserved, regardless of total-cardinality collisions. All active label vectors are realized in each tester domain.

Write a blockwise candidate as \(x_i\mapsto\epsilon_i x_i+a_i\), and fix \(J\). Let \(\ell(x)=\sum_{i\in J}v^J_ix_i\). Since the zero label vector is in the first tester, \(\ell(a)=0\). Preservation of that tester then says that the nonzero linear functional \(x\mapsto\ell(Ex)\) has the same kernel as \(\ell\), so it equals \(\lambda\ell\) with \(\lambda\in\mathbb F_3^\times\). The second tester forces \(\lambda=1\). Hence every \(\epsilon_i=1\) on \(J\), and \(\langle v^J,a\rangle=0\). After all tester pairs this is exactly (1). Conversely (1) preserves the entire hypergraph by construction. At \(m=1\) the nonexceptional case is \(D=0\), the closure is \(S_4\), and the empty hypergraph realizes it.

## 3. The sole exception in this class

If \(D=\langle v\rangle\) with all \(v_i\ne0\), reassign each local label \(x_i\) to \(v_ix_i\) through a local \(S_4\) permutation. The code becomes \(\sum_i a_i=0\) and its closure equals itself. The main construction, with trivial block-permutation group, gives the obstruction directly: outside the all-active layer, the zero-sum group and its extension allowing a common sign and arbitrary total phase have the same orbits. On the three orbit classes of the all-active layer the extension quotient acts as \(S_3\). Thus every binary orbit-coloring has a nontrivial additional symmetry. A ternary orbit-coloring exists, by using the labelled flag and within-block two-set graph to recover the labelled blocks (for \(m\ge2\)), and the three sums on the all-active layer; these domains are disjoint. At \(m=1\) this is the usual ternary pair coloring of \(V_4\).

The blockwise subgroup framework is compatible with the subdirect-sum formalism in [Grech–Kisielewicz (2023), §4](https://link.springer.com/article/10.1007/s10801-022-01214-2), but it uses the natural, nonregular \(A_4\) action; it is not the prior classification for subgroups of sums of regular actions. The exact dual-code dichotomy above is scoped to that four-point product and does not classify arbitrary lift groups with coupled signs or nontrivial block permutations.