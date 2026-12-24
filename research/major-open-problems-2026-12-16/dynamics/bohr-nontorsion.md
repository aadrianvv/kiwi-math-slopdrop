# Bohr-dense thinning in every countable nontorsion abelian group

This extends [the integer construction](bohr-dense-four.md) to the nontorsion case of the group variant suggested immediately after Problem 6.2 in [Griesmer §6](https://arxiv.org/pdf/2108.02190#page=17). We use the finite rotation theorem and the equivariant loop lemma from the integer note.

**Theorem.** Let \(G\) be a countable abelian group with an infinite-order element. Every Bohr-dense \(B\subseteq G\) contains a Bohr-dense subset \(B'\) such that, for every \(a\in G\), the Cayley graph whose symmetric distance set is \(((B'-a)\cup(a-B'))\setminus\{0\}\) has finite chromatic number. At \(a=0\) the upper bound is four. At every \(a\) it is at most four after deleting finitely many distances. We do not claim a matching four-color lower bound in general.

**Proof.** Fix an infinite-order element \(e\in G\). The homomorphism \(\langle e\rangle\to\mathbb Q\) sending \(e\) to \(1\) extends to a homomorphism \(L:G\to\mathbb Q\) by injectivity of the divisible group \(\mathbb Q\). We do not require \(L\) to be injective. The Bohr tests with target \(r\in G\) are
\[
  \min_{s\text{ inserted}}\max_i\|\alpha_i(s-r)\|<\eta,
   \qquad \alpha_i\in\operatorname{Hom}(G,\mathbb T).
\]
The space of fixed-length character tuples is compact as a closed subspace of a product of circles.

We use the same allocation of stages, targets, translated families, decreasing error bounds and open components of \(C(\mathbb R/T\mathbb Z,S^3)\) as in §§2–7 of the integer proof. In particular every \(r\in G\) is targeted infinitely often, the dimension of frequency tests tends to infinity, and the translates \(a\in G\) are activated one by one, starting with \(a=0\). The period \(T\) stays a power of two. At any one stage there is a real scale \(\lambda>0\). The constraint for an actually inserted step \(s\) in the family \(a\) is the old inequality (4) with continuous shift \(\lambda L(s-a)\). All bounds are strict during construction. The induction remembers, in each active family, a base map and two disk fillings witnessing that suitable 2-power repetitions of its circle-translation and scalar-phase orbit loops are null within the admissible component.

First change the scale to \(\lambda'>0\), arbitrarily close to \(\lambda\), so that \(\lambda'\) and all the finitely many \(\lambda' L(r-a)\) at the active translates are dyadic rationals. Such choices are dense: take dyadic multiples of a common denominator of these rational \(L\)-values. The old constraints still hold uniformly at the old base maps and on the entire images of the two loop disks, by compactness, strict slack, and the continuity of the shift action in the uniform topology. The boundary loops of these disks are unchanged: they depend only on the base map and the torus action, not the numerical values of the constrained shifts. Thus the same torsion invariant holds in the component at the adjusted scale.

In family \(a\), apply the integer note's topological lemma to
\[
 (g_aF)(x)=iF(x-\lambda' L(r-a)).
\]
It has 2-power order because the period is dyadic and the adjusted shifts are dyadic. As in §7 of that note, use common equivariant order \(m\), common repetition \(h\) and sufficiently small common tolerance for all the resulting compact families and their loop disks. Use the same periodic interpolation \(G_{\rm fin}\) of period \(2Q\) and finite multiplier set \(D\subset\mathbb N_{>0}\), furnished by (2) there. Write \(\lambda'=b_1/b_2\) in lowest terms, \(b_1,b_2>0\). For a large new power-of-two period \(P\) divisible by \(hT\), choose the largest multiple \(c\) of \(Tb_2\) not exceeding \(P/(Q\lambda')\), and set
\[
 y(x)=G_{\rm fin}(2Qx/P),\qquad w=r+c\,d\,e\quad(d\in D).
\]
For every proposed step \(w\), the shift for family \(a\) is
\(\lambda' L(w-a)=\lambda' L(r-a)+\lambda' c\,d\).
Its reduction modulo \(T\) equals that of the dyadic offset \(\lambda'L(r-a)\), since \(\lambda'c\in T\mathbb Z\). Its change of input to \(G_{\rm fin}\) differs from \(2d\) by at most
\[
 {2Q\over P}\big(|\lambda'L(r-a)|+\lambda' Tb_2\max D\big),
\]
uniformly as \(P\to\infty\). The old shifts are fixed reals, and their slow-profile perturbations are \(O(1/P)\). Thus the same old-margin and new-quarter-turn estimates, plus both loop contraction arguments of §4 of the integer note, work for these real shifts. In particular new base maps and new loop disks have been built for the proposed \(w\)'s jointly. The Bohr-frequency test is (2) applied to \(\beta_i=c\alpha_i(e)\) and centered at \(r\).

Now replace each proposed \(w\) by a finite list of actual steps \(s\in B\) such that \(\lambda'(L(s)-L(w))\) is close to \(0\bmod P\), and for each character tuple at least one member of the list also approximates that tuple at \(w\) to the required tolerance. Indeed the additional map \(g\mapsto \lambda' L(g)/P\bmod1\) is a character. Choose successive approximants by Bohr density and use a finite subcover of the compact character-tuple space; perform the earlier frequency test with half its target tolerance. As in the previous scale adjustment, choose the closeness modulo \(P\) using uniform slack over the **entire** new base maps and loop disks for all currently active families. The same compactly witnessed torsion invariant survives the replacements. Exclude all earlier actual steps, zero and the finitely many active translates from the list. This is possible because deleting any finite set preserves Bohr density in an infinite abelian group: its Bohr topology is Hausdorff and precompact with no isolated points.

At each stage view a real period map as a configuration on \(G\) by evaluation at \(x=\lambda' L(g)\). The scales and periods can vary; this is harmless since the space of these configurations has the fixed compact ambient space \((S^3)^G\). For each translated family a limit gives all the prescribed step inequalities in that family. The Hopf map and largest-coordinate coloring from the integer proof show that this family’s tail has a four-color distance graph. The tail is Bohr dense since every target is tested infinitely often. The finitely many earlier nonzero distances add a graph of finite degree, which has a finite coloring; take its product with the tail coloring. The family for \(a=0\) has no discarded prefix. This proves the theorem. \(\square\)
