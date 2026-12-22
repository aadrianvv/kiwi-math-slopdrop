# Banach's Baire-product continuity problem: positive for Polish groups, false in general

[Banach's Scottish Book Problem 45, printed pp. 123–124](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=136) asks whether an ordered product of abstract self-homomorphisms of a complete nonabelian metric group must be continuous if their product is of Baire class. The entry records the positive answer for two factors. The exact general statement is false already for four factors: the product can have Baire class one. In contrast it is true for every number of factors on a Polish group. More generally, an arbitrary continuous function of countably many abstract homomorphisms into a Polish group is continuous as soon as the composite is Baire-class on a Baire metrizable group.

The ordinary automatic-continuity theorem for an individual Baire-measurable homomorphism does not apply to a product of possibly nonmeasurable homomorphisms. No resolved all-factor version of the literal question was located in the targeted searches. The paper does not settle the nonseparable three-factor case, and the known two-factor case is included only with a proof.

## 1. The four-factor counterexample is genuinely Baire class one

Use the additive Cantor group \(K=\mathbb F_2^{\mathbb N}\) and its translations \(T_x\in\operatorname{Sym}(K)\). Choose three linearly independent elements \(a,b,c\in K\). Let \(s=(0\ a)\) and \(t=(b\ c)\) be the indicated transpositions, so \(st=ts\). Give the subgroup \(D=\langle T_x\ (x\in K),s,t\rangle\) of \(\operatorname{Sym}(K)\) the discrete topology, and equip \(G=K\times D\) with the product of a complete invariant metric on \(K\) and the discrete metric. It is complete, nonabelian, and nonseparable.

On \(G\) define the four abstract self-homomorphisms whose first component is zero and whose second components, on input \((x,\sigma)\), are
\[
 sT_xs^{-1},\qquad (st)T_x(st)^{-1},\qquad tT_xt^{-1},\qquad T_x .
\]
They are homomorphisms because \(x\mapsto T_x\) is one and all conjugators are fixed. Since \(T_x=T_x^{-1}\), \(s,t\) are involutions and commute, their ordered product in \(D\) is
\[
             sT_xtT_x^{-1}s^{-1}T_xt^{-1}T_x^{-1}
                    =[s,T_xtT_x^{-1}].
\]
The translated transposition is \((x+b\ \ x+c)\). Its support is disjoint from \(\{0,a\}\) except when \(x\) belongs to the four-point set \(E=\{b,c,a+b,a+c\}\). The product is therefore the identity off \(E\). At \(x=b\) the transpositions share exactly one point, and their commutator is not the identity. Thus the product is discontinuous there.

Since \(K\) is zero-dimensional, choose pairwise disjoint shrinking clopen cylinder neighborhoods of the four points in \(E\). Use the actual product value at each exceptional point throughout its cylinder and the identity outside all four cylinders. These continuous \(G\)-valued maps on \(G\) (depending only on \(x\)) converge pointwise to the product. This is Baire class one, not merely Borel measurability into a discrete group. Padding with identity-valued homomorphisms gives counterexamples for every \(n\ge4\).

This also answers [Plichko–Zagorodnyuk (1998), p. 487, Question 2](https://aplichko.orgfree.com/pdf/74.pdf#page=11) negatively in the same example. A discontinuous isotropic map in their sense would have a single null sequence producing a positive limsup of distances from the original values at **every** base point. Our product is locally constant at each base point with first coordinate outside the four-point exceptional set, so that requirement is impossible.

## 2. A closed-graph theorem for the separable range case

Let \(G\) be a Baire metrizable group, \(H\) a Polish group, \(\alpha:G\to H\) an abstract group homomorphism, and \(P:H\to Y\) continuous into a metrizable space. Suppose \(f=P\circ\alpha\) is continuous on a dense \(G_\delta\) subset \(B\) of \(G\), relative to that subset. Then \(f\) is continuous on \(G\).

This hypothesis holds for any countable Baire class into a metric target. For Baire class one the usual oscillation proof of the Baire theorem requires no separability of the range: on each nonempty open set the closed sets on which a defining sequence is eventually \(\epsilon\)-Cauchy cover, so one contains a smaller open set; continuity of a fixed term on that set makes the oscillation of the limit at most \(3\epsilon\) on a further nonempty open set. Iterate this for arbitrarily small \(\epsilon\). For higher countable classes restrict a defining sequence of lower-class maps to the intersection of their dense \(G_\delta\) relative-continuity sets. This intersection is still Baire and the sequence is now continuous there, reducing to class one. Alternatively, Baire-property measurability into a second-countable range suffices, by making the inverse images of a countable base relatively open on a common dense \(G_\delta\).

Let \(S=\operatorname{graph}(\alpha)\) and \(T=\overline S\subset G\times H\); both are subgroups. We use two projection facts, for \(\pi:G\times H\to G\). First, the projection of each nonempty relatively open subset of \(S\) is nonmeager in \(G\). Translate to the identity and take a rectangular neighborhood \((U\times V)\cap S\) inside it. Choose open identity neighborhoods \(U_0,V_0\) with \(U_0^{-1}U_0\subset U\), \(V_0^{-1}V_0\subset V\). Cover \(H\) by countably many left translates of \(V_0\). For each translate that meets the graph over \(U_0\), choose a point of that graph above \(g_j\in U_0\) in the corresponding piece. Dividing by that point shows that \(U_0\) is covered by the countably many \(g_j\)-translates of \(\pi((U\times V)\cap S)\). Baireness gives the assertion. Consequently the part of \(S\) over any comeager subset is dense in \(T\).

Second, \(\pi:T\to G\) is open. In the Polish-source case this is also the usual open-mapping theorem for Polish groups. In general the projection of a relatively open subset of \(T\) has the Baire property. To see it, it suffices to project a closed subset \(F\) of \(G\times H\) (relatively open sets in the closed metric subspace \(T\) are countable unions of closed sets). Cover \(H\) by a countably branching tree of nested closed sets \(H_s\) whose children cover each parent and whose diameters tend to zero down each branch, using a complete metric. Then
\[
 \pi(F)=\bigcup_{\xi\in\mathbb N^{\mathbb N}}\ 
          \bigcap_{k\ge1}\overline{\pi\bigl(F\cap(G\times H_{\xi|k})\bigr)} .
\]
The reverse inclusion follows by choosing approximants with first coordinates tending to the projected point and second coordinates in those nested sets; the second coordinates converge by completeness of \(H\), and \(F\) is closed. This is a Souslin operation on closed sets, and has the Baire property by [Nikodym's theorem, Kechris Corollary 29.14](https://ebooks.karbust.me/Mathematics/Alexander%20S.%20Kechris%20-%20Classical%20Descriptive%20Set%20Theory%20%281995%29%20%5B978-1-4612-4190-4%5D.pdf#page=246), valid in any topological space. For any identity neighborhood \(W\) in \(T\), choose a relatively open identity neighborhood \(W_0\) with \(W_0^{-1}W_0\subset W\). Its projection is nonmeager by the first fact applied to \(S\cap W_0\), so Pettis's category lemma makes \(\pi(W_0)^{-1}\pi(W_0)\subseteq\pi(W)\) a neighborhood of the identity. This proves openness.

Fix \((e,k)\in\ker(\pi|_T)\). Choose \(x_j\to e\) in \(G\) with \(\alpha(x_j)\to k\), possible by the metric graph closure. For every \(y\in B\cap\bigcap_j x_j^{-1}B\), approaching \(y\) along \(x_jy\) yields
\[
         P(k\alpha(y))=\lim_jP(\alpha(x_j)\alpha(y))
              =\lim_j f(x_jy)=f(y)=P(\alpha(y)).
\]
That set of \(y\)'s is comeager. The first projection fact and continuity of \(P\) extend the identity to \(P(kh)=P(h)\) for every \((g,h)\in T\). Therefore the continuous map \((g,h)\mapsto P(h)\) on \(T\) is constant on the fibers of the open surjection \(\pi\), so descends to a continuous function on \(G\), namely \(f\).

For Banach's Polish-group scope take \(\alpha=(U_1,\ldots,U_n)\) into the product Polish group and \(P\) the ordered multiplication map. Countably many homomorphisms are allowed if \(P\) is any continuous map on the countable product.

## 3. Two factors without separability (the previously known case)

Here \(a,b:G\to H\) are abstract homomorphisms between metrizable groups, \(G\) is Baire, and \(f=ab\) has a dense \(G_\delta\) relative-continuity set \(B\). For a sequence \(x_i\to e\) use the comeager set \(Y=B\cap\bigcap_i x_i^{-1}B\). Put \(a_i=a(x_i)\), \(b_i=b(x_i)\). For \(y\in Y\),
\[
 f(x_iy)f(y)^{-1}=a_i\,\operatorname{Ad}_{a(y)}b_i\longrightarrow e .
\]
Choose \(y,z,yz\in Y\), possible by taking any \(y\in Y\) and then \(z\in Y\cap y^{-1}Y\). Conjugating the convergence at \(z\) by \(a(y)\) and comparing with the convergence at \(yz\) gives \(\operatorname{Ad}_{a(y)}a_i\,a_i^{-1}\to e\) by canceling the common right factor \(\operatorname{Ad}_{a(yz)}b_i\). Conjugate and invert this fixed-parameter relation to get \(\operatorname{Ad}_{a(y)^{-1}}a_i\,a_i^{-1}\to e\). The convergence at \(y\), conjugated by \(a(y)^{-1}\), now yields \(a_i b_i\to e\). This proves continuity at the identity. To prove it at \(x_0\), apply the same reasoning to the Baire product \(u\mapsto f(ux_0)f(x_0)^{-1}=a(u)\operatorname{Ad}_{a(x_0)}b(u)\).