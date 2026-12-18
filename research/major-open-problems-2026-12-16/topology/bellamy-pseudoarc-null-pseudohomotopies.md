# Null pseudohomotopies for zero-dimensional sources

**Theorem.** Let \(P\) be a pseudo-arc, \(Z\) a zero-dimensional paracompact Hausdorff space (in the disjoint-open-refinement sense), and \(f:Z\to P\) continuous. For every \(a\in P\) there is a continuous \(H:Z\times P\to P\) with one parameter slice equal to \(f\) and another parameter slice constantly \(a\). In fact the parameter may be \(P\) itself with **any prescribed distinct endpoints** for the two slices. No surjectivity of \(f\) is needed.

The Cantor-source case was asked in **Question 1 on p.4** of [D. P. Bellamy, *A Null Pseudohomotopic Map onto a Pseudo-Arc*, Topology Proceedings 11 (1986), 1–5](https://topology.nipissingu.ca/tp/reprints/v11/tp11101.pdf#page=5). Bellamy constructed *one* null-pseudohomotopic surjection from a Cantor set and asked whether *every* such map is null-pseudohomotopic. [Kawamura (1989), Theorem 5](https://topology.nipissingu.ca/tp/reprints/v14/tp14204.pdf#page=4) already answered this question, including nonsurjective Cantor-source maps and a pseudo-arc parameter. The Cantor case is not new. The proof here uses Bellamy’s orbit/retraction construction with a continuously labelled lift instead of a compact set of representatives; it applies to the zero-dimensional paracompact sources and fixed endpoints stated above. It does not answer his Question 2 for a connected source. In particular, the non-pseudocontractibility results of [Sobolewski (2007)](https://doi.org/10.1016/j.topol.2007.06.010) and [Illanes (2012), Theorem 3](https://dml.cz/handle/10338.dmlcz/143195) for the identity and injective pseudo-arc self-maps are compatible with this statement. The 2020 study of [\(g\)-pseudo-contractibility for continua](https://doi.org/10.1016/j.topol.2020.107169) cites the 1986 construction, not a universal statement for zero-dimensional sources. No new priority is claimed for the original question.

## Orbit and continuous lift

Fix \(q\in P\), write \(D\) for its composant, and choose a nondegenerate proper subcontinuum \(W\) in another composant. Such \(W\) exists by the classical composant structure of an indecomposable metric continuum: there are multiple distinct composants, each dense and a union of proper subcontinua. By [Cornette's retraction theorem](https://doi.org/10.4064/cm-19-2-235-239), choose \(r:P\to W\) with \(r|_W=\mathrm{id}\). Set \(p=r(q)\); then \(p\in W\subset P\setminus D\).

Consider the closed stabilizer \(G_q=\{g\in\mathrm{Homeo}(P):g(q)=q\}\). It is Polish in the compact-open topology: \(\mathrm{Homeo}(P)\) has the compatible complete metric given by the sum of the sup distances on the map and its inverse. By the different-composant ordered-pair homogeneity of the pseudo-arc, \(G_q\) acts transitively on \(P\setminus D\). The latter is Polish since \(D\) is \(F_\sigma\). Therefore the evaluation
\[
 e:G_q\longrightarrow P\setminus D,\qquad e(g)=g(p)
\]
is a continuous open surjection by Effros' open orbit-map theorem. These are exactly the action and hypotheses verified in Bellamy's 1986 proof, pp.3–4, with the pair homogeneity and retraction inputs stated in its Lemmas 2–3. Here \(D\) is a **composant** (not a connected component).

Choose a homeomorphism \(h:W\to P\) such that \(h(p)=a\): \(W\) is again a pseudo-arc, and \(P\) is homogeneous. Apply Michael's zero-dimensional selection theorem to the sets
\[
 \Phi(z)=e^{-1}\bigl(h^{-1}(f(z))\bigr)\subseteq G_q .
\]
They are nonempty closed subsets of a complete metric space. They are lower semicontinuous because for every open \(U\subset G_q\) the inverse hit set is \((h^{-1}\circ f)^{-1}(e(U))\), open by the orbit-map theorem. Thus there is continuous \(z\mapsto g_z\in\Phi(z)\).

For clarity, the exact selection input can also be proved here directly. At stage \(j\) use a disjoint clopen refinement of the open hit-cover of \(Z\) by conditions that \(\Phi(z)\) meet a \(2^{-j}\)-ball. Choose the center as the constant approximate lift on each clopen piece. If stage \(j\) already has piecewise constant lift \(b\) with each fiber meeting \(B(b,2^{-j})\), choose the next centers in \(\Phi(z)\cap B(b,2^{-j})\) locally, taking a disjoint clopen refinement of these new hit neighborhoods inside the old pieces. The successive lifts have uniform distances \(<2^{-j}\), converge continuously by completeness, and the limit belongs to each closed fiber because the approximation errors tend to zero. This works in particular for the compact zero-dimensional Cantor source, where the refinements can always be taken finite.

## The two slices

Define \(H(z,y)=h(r(g_z(y)))\). Evaluation is jointly continuous in this topology. At \(p\) we have \(g_z(p)=h^{-1}(f(z))\in W\), and hence \(H(z,p)=f(z)\); at \(q\) we have \(g_z(q)=q\) and \(H(z,q)=h(r(q))=a\). The lift is indexed by the given source and the given \(f\); there is no assumption that an arbitrary Cantor surjection factors through Bellamy's single previously constructed surjection.

If the desired parameter endpoints are \(u\ne v\) in \(P\), let \(J\) be the minimal subcontinuum containing both. It exists as the intersection of the nested family of subcontinua containing them, by hereditary indecomposability; it is a pseudo-arc. Its two points are in distinct composants *within \(J\)*, since no proper subcontinuum of \(J\) contains both. By the same ordered-pair homogeneity there is a homeomorphism \(J\to P\) carrying \((u,v)\) to \((p,q)\). Precompose the parameter in \(H\) with the Cornette retraction onto \(J\) followed by this homeomorphism. This gives the specified endpoints and completes the proof.
