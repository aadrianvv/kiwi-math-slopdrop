# Weak equivariant normality of all normal actions does not characterize locally compact groups

**Theorem.** Let \(G\) be a first-countable, locally precompact Hausdorff topological group, and let \(X\) be a normal Hausdorff \(G\)-space, with no Lindelöf, metrizability, or cardinality hypothesis on \(X\). For \(A,B\subset X\), their image closures in the maximal equivariant compactification \(\beta_G X\) are disjoint if and only if
\[
  \overline{VA}\cap\overline{VB}=\varnothing
\]
for some identity neighborhood \(V\), with the closures on this line taken in \(X\). In particular \(X\) is \(G\)-Tychonoff, and any two disjoint closed invariant sets are separated by a bounded right uniformly continuous function.

This gives a negative answer to [Megrelishvili–Scarr 1998, Questions (2), p. 80](https://u.math.biu.ac.il/~megereli/MegSca98.pdf#page=12): can their Theorem 5.2, characterizing local compactness of \(G\) by \(G\)-normality of every normal \(G\)-space, replace “\(G\)-normal” by “weakly \(G\)-normal”? The usual additive group \(\mathbb Q\) is not locally compact, but every normal \(\mathbb Q\)-space is weakly \(\mathbb Q\)-normal. The same example answers the explicit follow-up immediately after [Megrelishvili 2007 Fact 3.2](https://u.math.biu.ac.il/~megereli/megrel_opit.pdf#page=5). It does not answer the preceding 1998 Questions (1) asking about **all Tychonoff** phase spaces. On the other hand, for **second-countable** \(G\) there is an exact replacement characterization:
\[
 G\text{ locally precompact}\quad\Longleftrightarrow\quad
 \text{every normal Hausdorff }G\text{-space is weakly }G\text{-normal}.
\]
The reverse implication is already implicit in the [1998 proof of Main Theorem 4.3, Claim 2 and the sentence following it, pp. 77–78](https://u.math.biu.ac.il/~megereli/MegSca98.pdf#page=10). It constructs a metrizable, not weakly \(G\)-normal action before applying the further surgery that produces a non-\(G\)-Tychonoff one. This direction is not a new counterexample construction. The [2023 Theorem 4.8](https://u.math.biu.ac.il/~megereli/23MaxEqComp_TopAppl.pdf#page=16) treats locally compact groups, and its Remark 4.9 records the non-locally-compact Polish obstruction. A targeted source search found no previous locally precompact positive result for arbitrary normal phase spaces or answer to the stated Questions (2).

## Countable base replaces the Lindelöf argument

We supply the change to the dyadic separation proof in *Rational actions are weakly equivariantly normal, with a locally precompact proximity theorem*. In its opening lemma the inputs are closed \(C,D\subset X\) such that
\(\overline{VC}\cap D=C\cap\overline{VD}=\varnothing\) for some symmetric identity neighborhood \(V\). Choose one symmetric precompact identity neighborhood \(L\subset V\). By normality there is an open \(J\supset C\) such that \(\overline J\cap\overline{VD}=\varnothing\). Let \((R_i)_{i\ge1}\) be a countable base of symmetric open identity neighborhoods. Define
\[
U_i=\bigcup\{O: O\text{ open in }X,\ R_iO\subset J\}.
\]
These open sets cover \(C\), since joint continuity at \((e,c)\) gives such an \(O\) for some \(i\). They satisfy \(R_iU_i\subset J\). For each \(i\), local precompactness gives finite \(F_i\subset L\) with \(L\subset F_iR_i\). The centers can be kept in \(L\) by first using a smaller symmetric neighborhood whose square is contained in \(R_i\), and moving each center to a point of \(L\) in the corresponding translate. Therefore
\[
 \overline{LU_i}\subset\bigcup_{a\in F_i}a\,\overline J,\qquad
 \overline{LU_i}\cap D=\varnothing,
\]
since \(a^{-1}D\subset VD\). Interchanging \(C,D\) gives a countable open cover \((U'_j)\) of \(D\) with \(\overline{LU'_j}\cap C=\varnothing\). Use the finite subtractions
\[
 P=\bigcup_i\left(U_i\setminus\bigcup_{j\le i}\overline{LU'_j}\right),\qquad
 Q=\bigcup_j\left(U'_j\setminus\bigcup_{i\le j}\overline{LU_i}\right).
\]
They are open neighborhoods of \(C,D\). If \(p\in P\) comes from index \(i\), \(q\in Q\) from index \(j\), then \(q\in Lp\) contradicts the subtraction in \(Q\) if \(i\le j\), or that in \(P\) if \(j<i\) (using \(L=L^{-1}\)). Thus \(LP\cap Q=\varnothing\), and \(WP\cap WQ=\varnothing\) for symmetric \(W\) with \(W^2\subset L\).

The rest of that proof uses only this opening lemma, not Lindelöfness: if \(C\perp D\) means their \(V\)-thickenings have disjoint closures, first apply the lemma to \(\overline{V_1C},\overline{V_1D}\) with \(V_1^2\subset V\), obtaining \(P,Q,W\) as above. Then \(U=W_0P\), for symmetric \(W_0\) with \(W_0^2\subset W\), satisfies \(C\perp X\setminus U\) and \(\overline U\perp D\). Indeed, for symmetric \(M\subset V_1\cap W_0\), the closures of \(MC,MD\) are in \(P,Q\), respectively; \(M(X\setminus U)\) misses the open \(P\), and \(M\overline U\subset\overline{WP}\) misses the open \(WQ\). Insert such an open set at each midpoint dyadic level between lower closed and upper open levels. The resulting Urysohn function \(f\) has \(\sup_x|f(gx)-f(x)|\le2\delta\) on a common symmetric identity neighborhood for each finite dyadic mesh \(\delta\), by advancing a set level by one grid interval. This proves RUC separation. Conversely any RUC separation supplies two disjoint closed thickenings by its uniform bound over \(V\). Invariant closed disjoint sets already satisfy the thickening condition, and a point and a closed set avoiding it do so by joint continuity and regularity. These yield weak equivariant normality and proper compactifiability, respectively.

The additive group \(\mathbb Q\) with its usual topology is a first-countable dense subgroup of \(\mathbb R\), hence locally precompact; it is not locally compact, since a locally compact subgroup of a Hausdorff topological group is closed. This establishes the strict distinction claimed above. In particular the old non-\(G\)-normal translation action on \(\mathbb R\) is consistent with the result: it involves only ordinary group-disjointness, not the stronger disjointness of the thickening closures or a pair of disjoint invariant sets.
