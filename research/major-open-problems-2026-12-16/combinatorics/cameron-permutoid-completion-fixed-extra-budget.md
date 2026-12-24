# Fixed additional points in Cameron's permutoid-completion problem

**Theorem.** Fix integers \(h,r\ge0\). Consider Cameron's permutoid instances on a finite input set \(A\), with at most \(r\) undefined input points per partial permutation. Ask whether they extend to permutations of a specified \(B=A\sqcup [h]\), preserving every forced product and taking the identity to the identity. The problem is in P if \(r=0\) or \(h+r\le2\), and NP-complete in all other cases. The hard instances have a common invariant auxiliary set on which the given partial maps are total and pairwise distinct. In particular every input composite is nonempty, so including or excluding empty composites makes no difference to the hardness theorem.

The same-set case \(h=0\) is the theorem in [the companion](cameron-same-set-permutoid-completion-np-complete.md), answering [Cameron's 2004 original](https://webspace.maths.qmul.ac.uk/p.j.cameron/odds/partial.pdf#page=2) and [2013 NP-completeness question](https://cameroncounts.wordpress.com/2013/12/23/the-sound-of-problems-falling/). The additional-point dichotomy is a neighboring finite-budget question, not a new answer to the unrestricted problem, which [Bridson and Wilton](https://doi.org/10.1017/fms.2017.6) proved undecidable. Here the \(h\) new points are interchangeable. Allowing any number up to \(h\) gives the same decision problem, since all unused new points can be fixed by every permutation. Searches for fixed-size/permutation-completion and finite-defect versions did not find this additional-point dichotomy.

We use right-to-left composition. A forced product \(ij=k\) means the given partial map \(p_k\) extends the actual composite \(p_i\circ p_j\).

## 1. Easy cases and one extra point

The certificate consists of the full tables on \(B\), so membership in NP, including checking the input promise, is immediate. When \(r=0\), extend each map by the identity on the new points. If \(h+r\le2\), each map has at most two unmatched inputs when considered on \(B\). Apply the companion's affine test on \(B\) to the forced products computed from the input partial maps (the inputs need not contain the identity on \(B\) in order to apply the test). More explicitly, each extension is \(U_iS_i^{a_i}\) for a prescribed completion \(U_i\), an unmatched-input transposition \(S_i\), and a bit \(a_i\) fixed to zero when there is only one completion. A product condition occupies one parity plane in the three bit slots; its permissible tuples have size \(0,1,2,4\), since equality of three of the four same-parity products forces equality of all four by transposition cancellation. Thus each nonempty condition is affine. Fix the identity's bit to its identity completion and solve by elimination. If \(|B|<2\) the unique permutations can be checked directly.

For \(h=1,r=2\), use the companion's hard instances on \(D\sqcup\{0,1,2\}\). All nonidentity partial maps have no defined entry involving point \(2\): on the core their only possible pins are \(0\mapsto0\) or \(1\mapsto0\). Remove point 2 from the ground set, restrict the identity, and designate 2 as the one new point. The defect is now at most 2. On two nonidentity labels the partial composite and whether its candidate target extends it are unchanged, even when that target is the identity. Pairs involving the identity simply force the same tautologies in the two versions, since auxiliary restrictions are distinct. The same full tables on \(D\sqcup\{0,1,2\}\) are therefore feasible in exactly the same cases. For \(h=0\) the companion gives hardness already at \(r=3\).

## 2. The target graph for at least two extra points

Let \(h\ge2\), and let \(C=\{a\}\sqcup[h]\) be the active set. Define a finite simple graph \(J_h\) on the permutations \(X\) of \(C\) with \(X^2=1\), including the identity. Join \(X,X'\) when
\[
 (XX')^3=1,\qquad XX'(a)\ne a.
\]
The criterion is symmetric because \(X'X=(XX')^{-1}\), and it excludes loops. The three transpositions on any three-point subset of \(C\) containing \(a\) form a triangle: products of distinct such transpositions are 3-cycles on those points. Thus deciding homomorphism of a finite simple graph \(\Gamma=(V,E)\) to \(J_h\) is NP-complete by [Hell–Nešetřil's graph homomorphism dichotomy](https://doi.org/10.1016/0095-8956(90)90132-J). Isolated vertices are harmless; we may append a disjoint edge to ensure \(E\ne\varnothing\).

## 3. Faithful short-product tags in polynomial size

Orient each edge for naming purposes and put
\[
 W_\Gamma=\langle x_v\ (v\in V):\ x_v^2=1,\ (x_vx_w)^3=1\ \text{for }\{v,w\}\in E\rangle,\qquad
 H=W_\Gamma *\Bigl(\mathop{*}_{e\in E}\langle g_e:g_e^2=1\rangle\Bigr).
\]
These are the Coxeter matrix with entry 3 on edges and \(\infty\) on nonedges, and a free product with one \(C_2\) per edge. For an oriented edge \(e=(v,w)\), put \(y_e=x_vx_w,\ \bar y_e=y_e^{-1},\ z_e=y_eg_e\). Use labels \(1,x_v,y_e,\bar y_e,g_e,z_e\).

We use the [Tits geometric representation](https://people.math.osu.edu/davis.12/davisbook.pdf#page=456) (Davis, Corollary D.1.2, printed p. 440), which in this Coxeter class is faithful and integral: \(x_v e_v=-e_v\), and \(x_v e_w=e_w+c_{vw}e_v\) for \(v\ne w\), with \(c_{vw}=1\) on edges and \(2\) on nonedges. Restricting the formula to the coordinate span of a subset shows that its abstract Coxeter group with the induced matrix embeds in \(W_\Gamma\): the restricted representation is its faithful intrinsic one. This also proves the analogous claim for any other Coxeter system of the same form. The labels inside \(W_\Gamma\) are distinct: the image of \(x_v-I\) is the \(v\) coordinate line, and the image of \(y_e-I\) or \(\bar y_e-I\) is the span of the edge's two endpoint coordinates. For the latter claim, \(y_e\) sends \(e_v\) to \(e_w\) and sends \(e_w\) to \(-e_v-e_w\); subtracting \(I\) gives independent vectors on that span. Moreover \(y_e\ne y_e^{-1}\), since \(y_e\) has exact order three. The other labels are distinguished by their reduced free-product forms.

We now construct a finite permutation action \(\rho\) on a set \(D\) such that, for all label triples,
\[
 \rho(i)\rho(j)=\rho(k)\quad\Longleftrightarrow\quad ij=k\text{ in }H .
\]
For each triple, write \(u=ijk^{-1}\) as a word in the generators. It uses at most six Coxeter letters in all and at most three selector letters. Keep the distinct vertex generators occurring in this word, with their induced Coxeter matrix, and add one new generator \(s\) with exponent 3 to every kept generator. Map every unkept generator to \(s\). This is a homomorphism: a relation involving one kept and one unkept generator holds by the new exponent 3, and an unkept–unkept edge maps to the relation \((ss)^3=1\). Retain used selector factors and map the rest to the identity. The map is injective on the free product of the retained standard Coxeter parabolic with the retained selector factors, by the preceding representation and reduced free-product forms. In particular it detects whether \(u=1\).

In the Coxeter factor of this bounded-rank image, take the integral geometric matrices and reduce modulo a fixed prime \(p>13^6+1\). Indeed the rank is at most 7, the matrix maximum row sum is at most 13 for a simple reflection, and every Coxeter syllable of the freely reduced word is represented by at most six Coxeter letters; hence any nonidentity difference from \(I\) has an entry of integer absolute value in \([1,13^6+1]\). Reduction preserves every nontrivial syllable and yields a free product of one finite group (a subgroup of \(\mathrm{GL}_7(\mathbb F_p)\), padding by identity as needed) and at most three \(C_2\) factors, without killing \(u\) if it was nontrivial. Identity of the projected word can be tested by the same modular matrix calculations and free reduction.

For each nontrivial projected word, let \(S\) comprise its successive reduced suffixes and the identity in that free product. For a finite factor \(K\), complete each nonempty \(S\cap Kt\) to a copy of the regular \(K\)-orbit \(Kt\), adjoining fresh points for that factor and orbit. Each factor acts on its completed orbits, fixing points adjoined for other factors. This defines an action of the free product; the marked suffixes reproduce the word trajectory from the identity to its nonidentity endpoint. All factors, the word length and the resulting block size are bounded by absolute constants, so the construction is algorithmic in constant time per contrast apart from reading the input labels and adjacencies. Take the disjoint union of these blocks over at most the cube of the label count. All true products hold because the blocks are actions of \(H\); every false product is detected by its block. Applying this to \((1,i,k)\) shows that auxiliary restrictions are pairwise distinct, and \(D\) is nonempty.

## 4. One missing input suffices when \(h\ge2\)

Let \(A=D\sqcup\{a,b\}\), so \(B=D\sqcup C\sqcup\{b\}\). Every label agrees with \(\rho\) on \(D\). Outside \(D\) the identity is total on \(\{a,b\}\), and the remaining pins are precisely
\[
 \begin{array}{c|ccccc}
 \text{label}&x_v&y_e&\bar y_e&g_e&z_e\\ \hline
 \text{entry}& b\mapsto b&b\mapsto b&b\mapsto b&a\mapsto a&b\mapsto a .
 \end{array}
\]
Each has just one missing input. An extension of any partial composite must have the same auxiliary table as that composite, so uniqueness holds, and every forced relation is a true product in \(H\).

Every completion preserves \(C\sqcup\{b\}\) because it gives a permutation on \(D\). The core maps for \(x_v,y_e,\bar y_e\) additionally fix \(b\), so restrict to \(C\). The products \(x_v^2=1,\ x_vx_w=y_e,\ y_e^2=\bar y_e,\ y_e\bar y_e=1\) are forced: on the two old core points each of these composites has only the entry \(b\mapsto b\), which its indicated target extends. The product \(y_eg_e=z_e\) is forced too, since on the old core its composite has empty domain. Thus the completed \(X_v\) are involutions or identities, and for every edge \(Y_e=X_vX_w\) satisfies \(Y_e^3=1\). If \(Y_e(a)=a\), the identities \(G_e(a)=a,\ Z_e(b)=a,\ Z_e=Y_eG_e\) force \(G_e(b)=a\), contrary to injectivity. The \(X_v\)'s are therefore a homomorphism \(\Gamma\to J_h\).

Conversely, given such a homomorphism, act on \(C\sqcup\{b\}\) by its vertex involutions extended to fix \(b\). The edge relations give an action of \(W_\Gamma\), and \(Y_e^{-1}(a)\in C\setminus\{a\}\). Act by \(g_e\) as the transposition swapping \(b\) and \(Y_e^{-1}(a)\); it fixes \(a\) and satisfies the free-factor relation. Then \(Z_e=Y_eG_e\) sends \(b\) to \(a\). This is an action of \(H\) on the enlarged core satisfying every pin. Combine it with the auxiliary action \(\rho\); every forced relation holds because it is a true relation of \(H\). The reduction is polynomial and proves hardness at defect 1, completing the classification.
