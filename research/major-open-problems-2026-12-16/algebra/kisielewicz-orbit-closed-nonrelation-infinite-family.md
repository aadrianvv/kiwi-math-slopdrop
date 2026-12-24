# Infinitely many orbit-closed permutation groups that are not relation groups

We answer Kisielewicz's BCC17.14 (DM356): **for every \(m\geq 1\) there is a transitive permutation group of degree \(4m\) that is 3-representable but not 2-representable.** For \(m=1\) it is the original Klein-four example. For \(m\geq2\) the groups are imprimitive and nonabelian. In fact each has a group extension of index \(6\) that fixes all but three of its subset orbits and acts on those three as the full symmetric group.

## 1. The four-point local action

Let \(B_1,\ldots,B_m\) be disjoint four-point sets, identified with a single model. In each \(B_i\), the six two-sets form three complementary pairs. Label the complementary pairs by \(x\in\mathbb F_3\) in the same way in each model. The induced action of \(S_4\) on the three labels is onto \(S_3\): for example, a three-cycle acts as a three-cycle, and a transposition interchanges two labels while fixing the third. Its kernel is the order-four double-transposition group \(V_4\), since those double transpositions fix the complementary pairs. The group \(V_4\) is transitive on the points and therefore on three-sets, and is transitive on the two two-sets of any one label: if a permutation in this regular action fixes one two-set, its stabilizer has order two, so the two-set orbit has order two. Equivalently, identify \(B_i\) with \(\mathbb F_2^2\); translations preserve precisely the two-sets of a given nonzero difference.

Each permutation of the three labels is written uniquely as
\[
x\longmapsto \epsilon x+a,\qquad \epsilon\in\{1,-1\},\ a\in\mathbb F_3.
\]
The translation-only preimage is \(A_4\), with quotient \(A_4/V_4\cong C_3\).

## 2. The construction and all subset orbits

Put \(\Omega=\bigsqcup_i B_i\) and work in the block-system stabilizer \(W=S_4\wr S_m\). A member \(g\in W\) permutes the \(m\) blocks by a permutation \(\pi\); its local bijection from \(B_i\) to \(B_{\pi(i)}\) acts on the labels by \(x\mapsto\epsilon_i x+a_i\). Define
\[
G_m=\{g\in W:\epsilon_i=1\ \text{for all }i,\ \sum_i a_i=0\},
\qquad
E_m=\{g\in W:\epsilon_1=\cdots=\epsilon_m\}.
\]
Composition shows \(E_m\) is a subgroup and the map \(E_m\to\operatorname{AGL}_1(\mathbb F_3)\) taking \(g\) to \(x\mapsto\epsilon_1 x+\sum_i a_i\) is a homomorphism: the intervening block permutation only reindexes the summands. It is onto, because a translation in a single block gives arbitrary \(a\), and using inversion labels in every block gives \(\epsilon=-1\). Its kernel is \(G_m\). In particular \(|G_m|=4^m3^{m-1}m!\). For \(m\geq2\) the group contains a local ternary translation coupled to its inverse in a second block; it conjugates \(V_4\) in the first block nontrivially, so \(G_m\) is nonabelian. Block permutations and independent \(V_4\) actions give transitivity.

For \(S\subseteq\Omega\) call a block *active* when \(|S\cap B_i|=2\). Its active blocks have well-defined labels. The following is the complete orbit calculation:

- If not all blocks are active, then the \(G_m\)-orbit, and also the \(E_m\)-orbit, is determined by the multiset of local sizes \(|S\cap B_i|\). First match these sizes by a block permutation. On each active block prescribe the translation taking its source label to its target label. Set the translation on one inactive block to cancel the sum of the prescribed translations, and use zero on any other inactive block. Each translation lifts to a local permutation. After fixing these label actions, the local \(V_4\) factors can match the actual subsets: on active blocks they act transitively within the given label, and on inactive blocks they are transitive at each size \(0,1,3,4\). Thus \(G_m\) is already transitive on the sets with that multiset.
- If all blocks are active, put \(s(S)=\sum_i x_i(S)\in\mathbb F_3\). The \(G_m\)-orbits are exactly the three classes of \(s\). Indeed, for two active label vectors of the same sum their coordinate differences are permissible local translations, after which the \(V_4\) factors match the individual subsets. The action of \(E_m/G_m\) on these three classes is the full affine group \(S_3\), since \(s(gS)=\epsilon_1s(S)+\sum_i a_i\).

These two lines explain the obstruction: an inactive block can absorb a phase change; only a fully active subset sees the total phase.

## 3. Three values suffice and two cannot

For \(m\geq2\), color the two-subsets lying within a block by \(1\), and all other two-subsets by \(0\). Independently color fully active subsets by their sum \(s(S)\in\{0,1,2\}\), and color all remaining subsets by \(0\). These rules do not overlap: fully active subsets have size \(2m>2\). A color-preserving vertex permutation preserves the distinguished graph of two-sets, a disjoint union of \(K_4\)'s, so it belongs to \(W\). Preservation of the fully active colors then says, for every vector \((x_1,\ldots,x_m)\in\mathbb F_3^m\),
\[
\sum_i(\epsilon_i x_i+a_i)=\sum_i x_i.
\]
All these vectors occur. At the zero vector we get \(\sum_i a_i=0\); changing one coordinate in turn gives \(\epsilon_i=1\) for every \(i\). The symmetry group is exactly \(G_m\). For \(m=1\), simply color the two-subsets by their local labels and give all other subsets color zero; the symmetry group is the kernel \(V_4\). In particular all the \(G_m\) are orbit closed: any permutation preserving every subset orbit preserves every invariant coloring, including this ternary one.

Conversely, let \(f:2^\Omega\to\{0,1\}\) be any \(G_m\)-invariant function. It is constant on each \(G_m\)-orbit. By the first orbit calculation \(E_m\) preserves \(f\) on all subsets that are not fully active. On the fully active subsets, \(f\) assigns two values to three orbit classes. Two classes therefore have the same value. A lift in \(E_m\) of the transposition of those classes is a symmetry of \(f\) outside \(G_m\). No such \(f\) can have \(G_m\) as its symmetry group. Identifying the set where \(f=1\) with a simple hypergraph proves the equivalent nonrelation claim.

The same argument permits restricting the block permutations both in \(G_m\) and in \(E_m\) to any prescribed *orbit-closed* permutation group \(L\leq S_m\). Outside the fully active sets, replace the multiset of sizes by the \(L\)-orbit of the ordered size vector. To prove orbit closure of the restricted \(G_m\), the union of its within-block two-set orbits still recovers the block system (for \(m\ge2\)); on the subsets that are unions of whole blocks, preservation of all orbits forces the block permutation to lie in \(L\); and the fully active class test forces the same local translation condition. Thus these are also orbit closed and not relation groups; they are transitive if \(L\) is. If \(L\) is represented by a \(k\)-valued Boolean function, use that function to color the whole-block unions, alongside the two within-block graph colors and the three fully active colors. For \(m\ge2\) these three test domains are disjoint and preserved once the blocks have been recovered. This gives \(\max(k,3)\) colors in that case.

## 4. Scope and prior sources

- [Kisielewicz, J. Algebra 199 (1998), 379–403](https://doi.org/10.1006/jabr.1997.7198) exhibits the degree-four exception and asks if there are others. His [BCC17.14, DM356, p.45](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=45) (Canterbury, 1999) asks exactly whether there are any other counterexamples. We give infinitely many of distinct degrees. The separate 1998 hierarchy conjecture, which asks for examples separating \(k\) and \(k+1\) at *every* \(k\), is not settled here for \(k\ge3\).
- [Dalla Volta–Siemons, J. Algebraic Combin. 35 (2012), Corollary 5.3](https://arxiv.org/pdf/1010.3536#page=10) asserted an infinite family of exceptions specifically among full wreath products with primitive component actions. Its proposed examples are not orbit closed, as recorded in the next primary source. Here the base action has a zero-sum constraint, so we do not assert that full-wreath-product claim.
- [Grech–Kisielewicz, J. Algebraic Combin. 57 (2023), 1045–1072, §1](https://link.springer.com/article/10.1007/s10801-022-01214-2#Sec1) record the defect in the earlier examples, give \(K_4\) as the only known exception, and conjecture that every finite orbit-closed permutation group, apart from a few exceptions, is a relation group. The construction above rules out the finite-exception reading; it does not preclude a classification by a small number of infinite families. Their positive theorems about simple groups and the previous abelian results are not contradicted.
