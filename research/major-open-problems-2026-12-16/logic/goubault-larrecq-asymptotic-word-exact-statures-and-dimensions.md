# Exact ranks of the spaces of finite and infinite words over a Noetherian alphabet

**Abstract.** We answer the \(\omega\)-word part, Question 2, of Jean Goubault-Larrecq's [20 December 2021 problem list](https://projects.lsv.ens-paris-saclay.fr/topology/?page_id=4549). For every Noetherian alphabet, the asymptotic subword spaces \(X^{\leq\omega}\) and \(X^\omega\) have exact dimension and stature formulas. Dimension uses only the alphabet's stature. Stature uses one additional ordinal, the stature of its Hoare powerspace, and cannot in general be determined by the two original alphabet ranks. For every finite pair of alphabet ranks the optimal lower and upper values are explicit. Neither spaces of trees nor words of arbitrary ordinal length are claimed here.

## 1. Statement and older exact inputs

The cited Question 2 asks for the statures and dimensions of finite and infinite word spaces, referring to Goubault-Larrecq, *Infinitary Noetherian constructions I. Infinite words*, [arXiv:1910.10054](https://arxiv.org/abs/1910.10054), published in Colloquium Mathematicum. We use exactly its asymptotic subword topologies (there are finite ordered open-letter tests and tests for infinitely many letters in an open set). Its Theorems 5.8 and 5.13 and Lemma 5.19 establish Noetherianity, identify the irreducible closed subsets and compare them, but do not evaluate either rank. Goubault-Larrecq–Laboureix, *Statures and Sobrification Ranks of Noetherian Spaces*, [arXiv:2112.06828](https://arxiv.org/pdf/2112.06828), supply the exact finite-word formulas (Theorems 12.13 and 12.22), the product rule (Theorem 10.9), and Hoare-powerspace bounds (Proposition 11.2); these are inputs, not new claims. The [transfinite sequel, Proposition 9.4](https://arxiv.org/pdf/2202.05047#page=20), gives upper bounds for the regular subword topology with a transfinite length bound, and expressly not exact formulas. Targeted searches did not locate the following formulas for the literal \(\omega\)-word question. The name “dimension” in the question means \(\operatorname{sob}\), not reduced \(\operatorname{rsob}\) nor finite Krull dimension.

Here \(|Z|_{\rm st}\) is the inclusion rank of the whole space in its lattice \(\mathcal C(Z)\) of closed subsets (the empty space has stature zero). Write \(S Z\) for the sobrification, with specialization inclusion of nonempty irreducible closed sets. For nonempty irreducible \(Z\), its reduced sobrification rank \(\operatorname{rsob} Z\) is the rank of the top element \(Z\) in \(S Z\); then \(\operatorname{sob} Z=\operatorname{rsob} Z+1\). We use \(\oplus,\otimes\) for Hessenberg natural sum and product; other ordinal operations are ordinary.

Assume first \(X\ne\varnothing\), and put \(a=|X|_{\rm st}\). Let \(a^\circ=a+1\) if \(a=\epsilon+n\) with \(\omega^\epsilon=\epsilon\) and \(n<\omega\), and let \(a^\circ=a\) otherwise. Let \(a'\) be \(a-1\) if \(a\) is positive finite, and \(a^\circ\) otherwise. Set
\[
B=\omega^{a^\circ}=\operatorname{rsob}(X^*),\qquad K=\omega^{\omega^{a'}}=|X^*|_{\rm st}.
\]
For \(Y=X^{\leq\omega}\) take \(H=\mathcal H_0 X\), the lower-Vietoris space of all closed subsets of \(X\); for \(Y=X^\omega\) take \(H=\mathcal H X=\mathcal H_0X\setminus\{\varnothing\}\). In either case let \(t=|H|_{\rm st}\). Set
\[
(b,e)=
\begin{cases}
(t_0,1),&t=t_0+1,\\
(t,0),&t\text{ is a limit}.
\end{cases}
\qquad\qquad
\boxed{\ |Y|_{\rm st}=K\,b+e\ }.
\]
Let \(h=a\) for \(X^{\leq\omega}\); for \(X^\omega\), let \(h=a-1\) if \(a\) is finite and \(h=a\) otherwise. Except when \(Y=X^\omega\) and \(a=1\),
\[
\boxed{\quad \operatorname{rsob}Y=B+h,\qquad \operatorname{sob}Y=B+h+1.\quad}
\]
If \(Y=X^\omega\) and \(a=1\), every letter is topologically indistinguishable and \(\operatorname{rsob}Y=0,\operatorname{sob}Y=|Y|_{\rm st}=1\); the stature formula already gives this. If \(X=\varnothing\), \(X^{\leq\omega}\) is the one-point space of the empty word, and \(X^\omega\) is empty.

Only one additional ordinal is needed on input: \(|\mathcal H_0X|_{\rm st}=1+|\mathcal H X|_{\rm st}\), since \(\varnothing\) in \(\mathcal H_0X\) has no proper open neighborhood. Thus the two values of \(t\) are the same if infinite, and differ by one otherwise.

## 2. A full-rank fiber over every proper suffix

Write \(Q=S(X^*)\) as a poset of finite-word products, equivalently nonempty irreducible closed subsets of the finite-word space. Its top element is \(q_*=X^*\). By Goubault-Larrecq's Theorem 5.13 and Lemma 5.19, the order on \(S Y\) is exactly the coordinatewise order on pairs
\[
(I,F)\in Q\times H,\qquad IF^*=I.
\tag{1}
\]
Indeed the product denoted there by \(P F^{\leq\omega}\) or \(P F^\omega\) is represented by \((P F^*,F)\); concatenating \(F^*\) again does not change it. Conversely every invariant pair in (1) is represented by that word product with \(P=I\). The orders on \(Q\) and \(H\) are inclusion. Here \(F^*\) is the set of all finite words on \(F\), including the empty word. All word products contain the empty word, so the sole pair above suffix \(F=X\) is the top \((q_*,X)\).

For every proper suffix \(F\in H\), choose a letter \(c\notin F\) and put \(C=\overline{\{c\}}^X\). Then
\[
j_F:Q\longrightarrow S Y,\qquad I\longmapsto(IC?F^*,F)
\tag{2}
\]
is an order embedding which sends \(q_*\) to \((q_*,F)\). The symbol \(C?\) means an empty word or one letter from \(C\). The first coordinate is a finite-word product and is \(F^*\)-invariant. Monotonicity is immediate. For reflection, a finite word \(w\) belongs to \(I\) if and only if \(wc\) belongs to \(IC?F^*\). The forward implication uses the optional \(c\). In the reverse implication the terminal \(c\) cannot be in \(F^*\). Either it is taken by the optional factor, so \(w\in I\), or it is in the \(I\)-factor, so \(w\) is a prefix of a word in \(I\) and belongs to \(I\) (closed finite-word sets are downward closed under subword). This witness requires no countability and no BQO assumption on the specialization of \(X\).

## 3. Dimension

In the suffix inclusion poset \(H\), the rank of \(X\) is \(h\) as stated. For \(\mathcal H_0X\) this is the definition of \(a\); removing the bottom from that order gives \(a=1+h\), hence the stated finite/infinite split. Section 2 identifies \(S Y\) with a subposet of \(Q\times H\), on which
\[
(I,F)\longmapsto \operatorname{rk}_{Q}(I)\oplus\operatorname{rk}_{H}(F)
\]
is strictly increasing; it follows that the rank at the top is at most \(B\oplus h=B+h\). The last equality holds because \(B=\omega^{a^\circ}>a\ge h\) (Goubault-Larrecq–Laboureix Lemma 12.4), and \(B\) is a single Cantor term.

For each proper suffix \(F\), the top of its fiber has rank at least \(B\) by (2). Induction using \((q_*,E)<(q_*,F)\) for \(E\subsetneq F\) therefore strengthens the bound to \(B+\operatorname{rk}_{H}(F)\) on each proper \(F\). If at least one proper suffix exists, the same supremum argument at \(F=X\) gives \(B+h\) there. Explicitly at positive suffix rank take the supremum of \(B+\operatorname{rk}_H(E)+1\) over all proper lower suffixes \(E\), using continuity in the right ordinal argument. The only nonempty-alphabet case with no proper suffix is \(H=\mathcal H X\) and \(a=1\); then \(S Y\) consists of the top alone.

## 4. Stature: the rank cost of one proper suffix step

Put \(P=H\setminus\{X\}\) and \(R=S Y\setminus\{(q_*,X)\}\), with the subspace topologies. Both \(H\) and \(S Y\) are sober Noetherian, so every closed set in either is a finite union of principal lower sets (finite irreducible decomposition and sobriety). It follows that \(\mathcal C(P)\) consists of finitely generated lower sets of its inclusion order, together with \(P\) if it is not already finitely generated. The same description holds for \(\mathcal C(R)\). In the unpunctured spaces all proper closed sets are exactly these finitely generated lower sets, interpreted as subsets of the punctured spaces. Furthermore \(R\) is finitely generated if and only if \(P\) is: projection sends finite generators to finite generators, and generators \(F_i\) of \(P\) lift to \((q_*,F_i)\) generating \(R\).

Let \(b_0=|P|_{\rm st}\). If \(P\) is finitely generated, \(t=b_0+1\): adjoining the old top \(X\) of \(H\) adds one new greatest closed set above the old greatest \(P\). If \(P\) is not finitely generated then \(t=b_0\): the ranks of respective top closed sets are the supremum over the same proper lower sets. In this case \(b_0\) is a limit. Indeed, any finitely generated lower set \(D\) has a proper finitely generated extension \(D\cup\downarrow F\) for \(F\in P\setminus D\), so the proper closed subsets have no maximal rank. This proves that \(b_0=b\) and the extra-top indicator is exactly \(e\) from Section 1. The empty punctured case is finitely generated, by the empty set.

**Upper bound on \(R\).** Under (1), the order embedding \(R\to Q\times P\) pulls every closed set of \(R\) back from a closed set of the product. For a finite union of principal lower sets use the corresponding union of closed rectangles \((\downarrow I)\times(\downarrow F)\); the whole space pulls back from the whole product. Thus taking closure of images sends \(\mathcal C(R)\) strictly monotonically into the closed lattice of the product: the preimage of that closure is the original closed set, using any closed lift. No continuity of the order embedding needs to be assumed. The product theorem, and invariance of stature under sobrification, give
\[
|R|_{\rm st}\ \le\ |Q|_{\rm st}\otimes |P|_{\rm st}
        = K\otimes b=K\,b.
\tag{3}
\]
For the last equality \(|P|_{\rm st}\le|\mathcal H_0 X|_{\rm st}\le \omega^a\). Hence its Cantor exponents are at most \(a\). When \(a>1\), the single exponent \(\omega^{a'}\) of \(K\) is strictly greater than \(a\) and is itself a single Cantor term; for every smaller exponent \(\delta\), \(\omega^{a'}\oplus\delta=\omega^{a'}+\delta\). This gives \(K\otimes b=Kb\). If \(a=1\), \(P\) has zero or one point and the identity holds directly.

**Matching lower bound on \(R\).** For a finitely generated lower set \(D\subseteq P\), let \(R_D\) be the subspace of \(R\) with suffix in \(D\); it is a finitely generated closed lower set with generators \((q_*,F_i)\) whenever \(D\) has generators \(F_i\). We claim
\[
\operatorname{rk}_{\mathcal C(R)}(R_D)
   \ \ge\ K\,\operatorname{rk}_{\mathcal C(P)}(D).
\tag{4}
\]
For \(A\subsetneq D\) in \(\mathcal C(P)\), choose \(F\in D\setminus A\); \(A\) is finitely generated. The map on the full closed-set lattice of the sober space \(Q\),
\[
L\longmapsto R_A\cup\downarrow_R j_F[L],
\tag{5}
\]
is an order embedding into \(\mathcal C(R)\), lands below \(R_D\), and sends the bottom to \(R_A\). To see closedness, express \(L\) as a finite union of principal lower sets of \(Q\); then its image's downward closure in (5) is generated by the images of their finitely many generators. To see reflection, test at the images \(j_F(I)\); none is in \(R_A\) since \(F\notin A\), and (2) exactly recovers membership \(I\in L\). Since the top of \(\mathcal C(Q)\) has rank \(K\), (5) proves that the rank of \(R_D\) is at least the rank of \(R_A\) plus \(K\), in ordinary ordinal addition. Formally, every monotone strict map from a well-founded poset landing above rank \(s\) sends an element of rank \(r\) to rank at least \(s+r\), by ordinal induction. Thus (4) follows by induction on \(\operatorname{rk}(D)\), using
\[
\sup_{A\subsetneq D}K\big(\operatorname{rk}(A)+1\big)
        =K\,\operatorname{rk}(D)
\]
when \(D\ne\varnothing\), with the empty case immediate.

If \(P\) is finitely generated, (4) at \(D=P\) gives \(|R|_{\rm st}\ge Kb\). Otherwise \(b\) is a limit, with ranks of finitely generated \(D\subsetneq P\) cofinal in \(b\), so (4) and ordinal continuity give the same inequality. Together with (3), \(|R|_{\rm st}=Kb\). As in the suffix-space calculation, adding the removed top contributes one to the stature exactly if \(R\) was already finitely generated; otherwise the supremum is unchanged. Stature does not change on passing from \(Y\) to \(S Y\) (the same open lattice). This proves \( |Y|_{\rm st}=Kb+e\).

## 5. Dependence on alphabet ranks and optimal finite bounds

The two alphabet ranks need not determine stature. A three-point poset with two minimal elements below a common top, and a two-point chain plus an isolated point, both have stature \(3\) and dimension \(2\) in their Alexandroff topologies. They have respectively \(5\) and \(6\) lower sets, including the empty set. Those are exactly the point counts, hence statures, of their finite \(\mathcal H_0 X\)'s. The formula gives distinct statures for both word constructions. Thus a claim of a universal expression in only the two alphabet ranks would be false.

More generally if the alphabet has finite stature \(n\), its \(T_0\) quotient is a finite poset on \(n\) points. Indeed any \(k\) distinct \(T_0\) points form a finite \(T_0\) subspace of stature \(k\), and subspaces cannot increase stature. Finite \(T_0\) spaces are Alexandroff, \(n\) is their cardinality, and their sobrification dimension is the poset height \(d\). Write \(n=qd+r\) with \(0\le r<d\), \(n,d\ge1\). The minimum and maximum possible numbers \(L\) of lower sets are
\[
L_{\min}=1+(d-r)(2^q-1)+r(2^{q+1}-1),
\qquad
L_{\max}=(d+1)\,2^{n-d}.
\]
A fixed \(d\)-chain bounds the number above by its \(d+1\) initial segments times arbitrary subsets of the remaining vertices; equality is realized by that chain disjoint from \(n-d\) isolated points. For the lower bound partition by rank \(1,\ldots,d\) (all levels nonempty), then add all comparisons from each lower rank to each higher rank. Adding comparisons can only remove lower sets. The ordinal sum of the antichain ranks of positive sizes \(n_i\) has exactly \(1+\sum_i(2^{n_i}-1)\) lower sets, minimized at sizes differing by at most one by the elementary exchange inequality. The balanced ordinal sum attains the result. Thus the optimal finite-alphabet statures are \(K(L_{\min}-1)+1\) and \(K(L_{\max}-1)+1\) for \(X^{\leq\omega}\), and \(K(L_{\min}-2)+1\) and \(K(L_{\max}-2)+1\) for \(X^\omega\).

For infinite \(a\), both versions have the same \(t\). If \(G_K(s)=Ks\) at limit \(s\) and \(G_K(s+1)=Ks+1\), the general bounds from Goubault-Larrecq–Laboureix become \(G_K(a)\le |Y|_{\rm st}\le G_K(\omega^a)\), interpreting the formula at any positive ordinal. The lower bound is attained for every infinite \(a\) by the ordinal chain with Alexandroff topology (their Example 11.5); the upper bound is attained whenever their Hoare upper bound is attained, in particular at critical ordinals by Remark 11.7 and at \(a=\omega^\omega\) by the end of §11.3. We do not assert this rough upper envelope is sharp at every prescribed infinite pair of alphabet ranks. The exact stature formula applies in all those cases by using the single additional Hoare invariant.
