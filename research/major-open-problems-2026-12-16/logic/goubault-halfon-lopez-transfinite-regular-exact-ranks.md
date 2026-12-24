# Exact stature and sobrification ranks for all regular transfinite word bounds

**Answer to the second concluding question** of [Goubault–Larrecq, Halfon and Lopez, *Infinitary Noetherian Constructions II*, Colloquium Math. 2023, §11, PDF pp. 24–25](https://arxiv.org/pdf/2202.05047#page=24). For any Noetherian alphabet \(X\), we compute both ranks of the regular subword topology on \(X^{<\omega^\beta}\) and \(X^{\le\omega^\beta}\), for every ordinal \(\beta\). These are all bounds in their Definition 3.2. We also give the ranks of the exact-length subspace \(X^{\omega^\beta}\). The original Proposition 9.4 only supplies upper bounds. The question concerns the **regular** topology, not the possibly finer exact-specialization topology of our separate [answer to their first question](goubault-halfon-lopez-exact-transfinite-subword-topology.md). The previously computed \(\omega\)-ranks in the [Part I companion](goubault-larrecq-asymptotic-word-exact-statures-and-dimensions.md) are the first infinite level of the method; the \(\beta=1\) strict-bound formulas are prior.

## 1. Statement

Write \(\|Y\|\) for the rank of the whole space in its inclusion-ordered lattice of closed subsets (empty set has rank zero), and \(\operatorname{sob}Y\) for the ordinal rank of the sobrification under inclusion of nonempty irreducible closed subsets. Each space below, apart from trivial possible empty spaces and the exact length \(1\), is irreducible if nonempty, and its reduced rank \(\operatorname{rsob}Y\) is the rank of its single top irreducible closed set. Thus \(\operatorname{sob}Y=\operatorname{rsob}Y+1\) in these cases. Put \(a=\|X\|\). Use ordinary ordinal operations unless \(\oplus,\otimes\) are written for Hessenberg natural sum/product.

Assume \(a\ge1\) and \(\beta\ge1\). As in [Goubault–Larrecq–Laboureix, §12](https://arxiv.org/pdf/2112.06828#page=36), define \(a^\circ=a+1\) if \(a=\eta+n\) with \(\omega^\eta=\eta\) and \(n<\omega\), and \(a^\circ=a\) otherwise. Let \(a'\) be \(a-1\) for positive finite \(a\), and \(a^\circ\) otherwise. For \(\beta>0\), let \(\ell(\beta)\) be its largest Cantor exponent, characterized by \(\omega^{\ell(\beta)}\le\beta<\omega^{\ell(\beta)+1}\).

Define two explicit ordinal recursions, ordered first by \(\beta\), then by \(a\):
\[
\begin{split}
 f(a,1)&=a^\circ,\\
 f(a,\beta)&=\sup\bigl(\{a^\circ\}\cup\{f(c,\beta)+1:0<c<a\}
                         \cup\{f(a,\gamma)+1:1\le\gamma<\beta\}\bigr)\quad(\beta>1),\\
 g(a,1)&=a'\qquad(a>1),\\
 g(a,\beta)&=\sup\bigl(\{a',\,\ell(\beta)+1\}
                         \cup\{g(c,\beta)+1:1<c<a\}
                         \cup\{g(a,\gamma)+1:1\le\gamma<\beta\}\bigr)
                         \quad(a>1,\ \beta>1).
\end{split}
\]
They are strictly increasing in each defined variable; on the initial slice this is the usual monotonicity of \(a^\circ,a'\), and all other strict comparisons are terms of the defining supremum. Put
\[
 R(a,\beta)=\omega^{f(a,\beta)},\qquad
 K(a,\beta)=
 \begin{cases}
 \omega^\beta,&a=1,\\
 \omega^{\omega^{g(a,\beta)}},&a>1.
 \end{cases}
\]
The two exact answers at the strict bound are
\[
  \operatorname{rsob}(X^{<\omega^\beta})=R(a,\beta),\qquad
  \|X^{<\omega^\beta}\|=K(a,\beta).                              \tag{1}
\]

For \(Y=X^{\le\omega^\beta}\) take \(H=\mathcal H_0 X\), the lower-Vietoris space of all closed subsets of \(X\); for \(Y=X^{\omega^\beta}\) take \(H=\mathcal H_0 X\setminus\{\varnothing\}\). Let \(t=\|H\|\), \(h=\operatorname{rk}_{(H,\subseteq)}(X)\), and let \((b,e)=(t_0,1)\) if \(t=t_0+1\) is a successor, or \((t,0)\) if \(t\) is a limit. Then
\[
 \|Y\|=K(a,\beta)\,b+e,\qquad
 \operatorname{rsob}Y=R(a,\beta)+h.                              \tag{2}
\]
The rank formula in (2) is replaced by \(\operatorname{rsob}Y=0\) when \(a=1\) and \(Y=X^{\omega^\beta}\); its stature formula is unchanged. For inclusive length \(h=a\). For exact length \(h=a-1\) at finite \(a\) and \(h=a\) otherwise.

There is no \(T_0\) assumption. The regular closed generators, which are finite concatenations of bounded-length sets with closed letter supports and traces of these on the chosen length space, all pull back from the \(T_0\) quotient. Conversely any such generator on the quotient lifts, so word spaces have the same open lattices and sobrifications as their \(T_0\)-alphabet versions. In particular \(a=1\) means all letters are topologically indistinguishable. For the trivial bound \(\omega^0=1\), \(X^{<1}\) is the one-point empty-word space. The space \(X^{\le1}\) adds a bottom empty word to \(X\) (nonempty closed sets are \(F?\) for \(F\) closed in \(X\)); its stature and sobrification rank are respectively \(1+\|X\|\) and \(1+\operatorname{sob}X\), and \(X^1\) is \(X\). If \(X\) is empty, the word spaces containing length zero are singleton, and the positive exact-length spaces are empty.

## 2. Canonical products and the strict-bound reduced rank

Use the original paper's regular closed generators and Theorem 9.3: for each bound the nonempty irreducible closed sets are exactly its permitted finite atom products, and general closed sets are their finite unions. Atoms have nonempty closed support \(D\) and are \(D^{<\omega^\gamma}\) or \(D^{\le\omega^\gamma}\) for \(\gamma\ge1\), or \(D?\) (zero or one letter), the latter with \(D\) irreducible closed. Products have unique reduced expressions by Corollary 7.9. The empty product is the singleton empty-word set. All these closed sets are lower for ordinary subword embedding. Cutting or restricting to a closed letter support does not change the regular topology: intersect each closed support in each generator with that support. [Lemmas 5.1 and 10.6](https://arxiv.org/pdf/2202.05047#page=22) give continuity and closedness of concatenation of two strict-bound words, or a strict word followed by an inclusive-bound word at the same indecomposable length. We use \(\beta=1\) in (1) from Goubault–Larrecq–Laboureix, Theorems 12.13 and 12.22.

For each atom on letter support \(D\) of stature \(d\), give \(D?\) weight \(d\). Give a strict infinite-bound atom \(D^{<\omega^\gamma}\) weight \(W=\omega^{f(d,\gamma)}\), and its inclusive version weight \(W\cdot2\). The weight of a reduced product is the natural sum of its atom weights. We claim the weight is strictly increasing with strict inclusion. To compare products, one may group the consecutive source atoms into one possibly empty group for each target atom, each group's product contained in its target atom. Here is the original §§6–7 comparison in this form. If the next source atom does not fit the first target atom, discard that target atom by Lemma 7.5. If it fits strictly in length bound, or if the bounds coincide and the target bound is indecomposable, continue testing remaining source atoms against that same target; the used atoms fit together because they have supports within the target support and their lengths sum within its bound. If a source atom fits the same **inclusive** bound, use it as the final atom of the group and pass to the next target atom, which is licensed by Lemma 6.4(2). This also covers single-letter atoms. Continuing either consumes all source atoms or makes inclusion impossible. Empty groups may be added at the end. Conversely such a grouping implies inclusion by concatenation. The grouping is being applied to the original reduced source expression.

For a group contained in a strict atom of weight \(W\), all its atom weights are \(<W\) unless it contains that exact atom, by strictness of \(f\) and strict inclusion of support implying strictly smaller stature. An optional atom's weight is smaller since \(f(d,\gamma)\ge d^\circ\) and \(d<\omega^{d^\circ}\). If the target atom occurs itself in the group it absorbs any adjacent atom there, so reducedness forces it to be the only atom. Otherwise the natural sum of the smaller weights is \(<W\). For a group in an inclusive atom of weight \(W\cdot2\), at most one atom may use that same inclusive length, and then it is final (a word of exact length \(\omega^\gamma\) cannot be followed by a nonempty piece within this bound). If it also has the full support, it absorbs all preceding atoms, leaving an identical singleton group. If the full strict atom of weight \(W\) occurs, it absorbs all adjacent shorter-fit atoms before the possible final inclusive atom; a final inclusive atom of smaller support has weight \(<W\), so the group weight is \(<W\cdot2\). All other groups have only atom weights \(<W\). A group in a one-letter atom is empty or a single one-letter atom on a smaller or equal support, with equal weight only for equality. These are precisely the immediate absorptions in Lemma 7.1. Thus equality in the natural-sum comparison forces exactly the identical product. The top \(X^{<\omega^\beta}\) has weight \(R(a,\beta)\), giving the upper rank in (1).

For the rank lower, induct on \((\beta,a)\), using two independent operations. Write \(\mu=\omega^\beta\). First, for any nonempty proper closed support \(E\subsetneq X\), choose \(c\notin E\) and \(C=\overline{\{c\}}\). Let
\[
 P_n=(E^{<\mu}C?)^n.
\]
There is an order embedding of \(S(E^{<\mu})\) into the interval from \(P_{n-1}\) to \(P_n\), sending \(I\) to \(P_{n-1}IC?\). To reflect inclusion, test \(c^{n-1}wc\) for \(w\in E^{<\mu}\): its \(n\) occurrences of \(c\) must occupy every optional slot, so the intervening \(w\) belongs to \(I\) exactly when this test belongs to the product. The image of the smallest irreducible is at least \(P_{n-1}\). An order embedding starting above rank \(s\) adds at least \(s\) on the left of each source rank, by ordinal rank induction. Therefore \(P_n\) has rank at least \(R(\|E\|,\beta)\cdot n\), giving the support term \(\omega^{f(\|E\|,\beta)+1}\) in the limit. The ranks of proper closed \(E\) satisfy \(\sup_{E\subsetneq X}(\|E\|+1)=a\); for each \(0<c<a\) some such \(E\) has stature \(\ge c\).

Second, if \(\nu=\omega^\gamma\), \(1\le\gamma<\beta\), let \(P_n=(X^{\le\nu})^n\) mean the concatenation product. The map \(I\mapsto P_{n-1} I\) from \(S(X^{<\nu})\) is an order embedding between \(P_{n-1}\) and \(P_n\). Test a fixed-letter word of length \(\nu(n-1)\) followed by \(w\) of length \(<\nu\). In any such factorization the first \(n-1\) factors must have total length \(\nu(n-1)\): any smaller length, followed by a word of length \(<\nu\), remains \(<\nu(n-1)\) by indecomposability and division into \(\nu\)-blocks. The exact suffix \(w\) is therefore recovered. Iteration gives the term \(\omega^{f(a,\gamma)+1}\). Lastly the finite-word top sits closed and irreducible below the strict bound, giving the \(a^\circ\) term. Taking the supremum proves the reduced-rank lower and (1)'s first assertion.

## 3. Inclusive and exact-length strata from a strict-bound rank

We give the transfer at one \(\mu=\omega^\beta\), \(\beta\ge1\). Put \(Q=S(X^{<\mu})\) with top \(q_*=X^{<\mu}\). A permitted irreducible product in the inclusive space either has only short words or has exactly one final inclusive-length \(\mu\) atom. Thus the irreducibles are normalized pairs
\[
   (I,D)\in Q\times H,\qquad I D^{<\mu}=I,
\]
represented by \(I D^{\le\mu}\). Indeed, for an original expression \(J D^{\le\mu}\), replace \(J\) by \(I=J D^{<\mu}\); these are irreducible products by Theorem 9.3, and \(I\) is exactly the short-word trace. The long constant words \(d^\mu\) in the product recover \(D\), since a bounded prefix cannot consume all their positions. Consequently inclusion is precisely coordinatewise. Short-only products have \(D=\varnothing\). For the exact-length space, trace the nonempty-\(D\) products: every short word in one can append a constant tail on \(D\), so its long trace is dense (regular closed sets are subword-lower). Conversely closure of a nonempty irreducible in the length subspace is an irreducible of the inclusive space, and the original set is its trace. This gives the same pairs and order, now requiring \(D\ne\varnothing\).

For every proper \(D\), fix \(c\notin D\) and \(C=\overline{\{c\}}\). The map
\[
 j_D:Q\to Q\times\{D\},\qquad I\longmapsto (I C? D^{<\mu},D)
\]
is an order embedding into the normalized fiber and sends \(q_*\) to the top of the fiber. Testing \(wc\) recovers membership \(w\in I\): the final \(c\) is outside \(D\), so the last letter is either used in the optional factor or is already in a word of \(I\), of which \(w\) is a prefix. At \(D=X\) the only normalized pair is \((q_*,X)\). Sobrification ranks of pairs are bounded above by the natural sum of their two coordinate ranks. If the strict-bound reduced rank is \(R=\omega^{f(a,\beta)}>a\), the top's upper bound is \(R\oplus h=R+h\). Each proper fiber top has rank at least \(R\) via \(j_D\). Starting at these tops and using inclusion of the entire fibers' top pairs, rank induction on \(D\) gives \(R+\operatorname{rk}(D)\), including at the global top provided a proper suffix exists. In the exact-length singleton-alphabet case there is no proper suffix and the space is a one-point quotient. Removing the empty subset from \(H_0X\) subtracts the initial bottom from its rank order, so \(a=1+h\) for the exact-length choice and gives the stated values of \(h\).

For stature, let \(P=H\setminus\{X\}\) and puncture the normalized pairs at \((q_*,X)\), calling the latter subspace \(V\). Both unpunctured spaces are sober Noetherian: for \(H\) use [Goubault–Larrecq–Laboureix, §11](https://arxiv.org/pdf/2112.06828#page=27), and for the pairs use the sobrification. Hence every closed set there is a finite union of principal lower sets. In either punctured space the proper closed sets are finite unions of principal lower sets, as traces of such unions in the unpunctured space. The whole puncture is finitely generated iff its unpunctured stature is one more than its punctured stature; otherwise the proper closed sets in the two lattices coincide and have no maximal rank, since any finitely generated proper lower set can be extended by one new principal lower set. Moreover \(P\) is finitely generated iff \(V\) is (project generators, or lift a generator \(D\) to \((q_*,D)\)). Thus \(\|P\|=b\), and adding back the top in \(V\) contributes exactly \(e\).

The coordinate order embedding of \(V\) in \(Q\times P\) lifts closed sets: use finite unions of principal rectangles and use the whole product for the whole puncture. Taking closures of the images is therefore a closed-lattice order embedding, since intersecting back along the map recovers the original closed set. The natural-product theorem [Goubault–Larrecq–Laboureix, Theorem 10.9](https://arxiv.org/pdf/2112.06828#page=25) and invariance under sobrification give
\[
   \|V\|\le\|Q\|\otimes\|P\|=K\otimes b=Kb.                    \tag{3}
\]
Here \(b\le\|\mathcal H_0X\|\le\omega^a\) by their Proposition 11.2. If \(a>1\), the single exponent \(B=\omega^{g(a,\beta)}\) of \(K\) is \(>a\), since \(g(a,\beta)\ge a'\) and \(\omega^{a'}>a\). Thus every exponent \(\delta\) in \(b\) has \(B\oplus\delta=B+\delta\), proving (3). For \(a=1\) the suffix puncture has at most one point and there is no product issue. In particular the inclusive upper bound needed below is
\[
 \|X^{\le\mu}\|\le K(a,\beta)\,\omega^a+1.
\]
This upper argument is valid whenever the strict-bound stature \(K\) is already known.

For the other direction of (3), for finitely generated \(D\subseteq P\), let \(V_D\) be the entire union of fibers indexed by \(D\); it is closed by lifting generators to their fiber tops. For any proper closed \(A\subsetneq D\), choose \(F\in D\setminus A\). Send each closed \(L\subseteq Q\) to \(V_A\cup\downarrow j_F[L]\) (downward closure in \(V\)). This is closed because \(Q\) is sober Noetherian and \(L\) is finitely generated; it reflects order by testing at \(j_F(I)\), whose suffix is outside \(A\). It inserts a copy of the entire \(Q\) closed lattice between \(V_A\) and \(V_D\). Thus the rank of \(V_D\) is at least the rank of \(V_A\) plus \(K\). Induction gives \(\operatorname{rk}(V_D)\ge K\,\operatorname{rk}(D)\). If \(P\) is finitely generated apply this at \(P\); otherwise take the supremum over its finitely generated proper subsets. This proves equality in (3) and hence (2), conditional only on the already computed strict-bound ranks.

## 4. Exact stature at every strict bound

For \(a=1\) regular word spaces reduce to a single letter and all initial length cuts are closed, so the strict-bound stature is \(\omega^\beta\). Assume \(a>1,\beta>1\) and induct first on \(\beta\), then on \(a\). A proper closed subset of \(X^{<\omega^\beta}\) is a finite union of proper atom products. A proper product cannot contain the full top atom as a factor, since all other factors allow the empty word. Each of its atoms has stature strictly below \(K=K(a,\beta)\):
* An optional atom has stature at most \(1+a\), which is \(<K\).
* A strict atom of the same length bound on a proper closed support of stature \(c<a\) has stature \(K(c,\beta)\) by induction. For \(c=1\) this is smaller because \(g(a,\beta)\ge\ell(\beta)+1\); for \(c>1\) use the support term \(g(c,\beta)+1\).
* Any smaller-length atom is bounded in stature by the inclusive space for the whole alphabet at \(\nu=\omega^\gamma,\gamma<\beta\). By the already known smaller strict-bound rank and §3, its stature is at most \(\omega^{B+a}+1\), where \(B=\omega^{g(a,\gamma)}>a\). Since \(B+a<B\cdot2<\omega^{g(a,\gamma)+1}\le\omega^{g(a,\beta)}\), this is \(<K\).

Each product word set is the continuous image, by concatenation, of the finite Cartesian product of its atom spaces. Its stature is thus at most the natural product of their statures. A finite union has stature bounded by their natural sum (for example via continuous surjection from their coproduct). Finite natural sums and products of ordinals \(<\omega^{\omega^{g(a,\beta)}}\) remain strictly below it, since their leading Cantor exponents are below the additively indecomposable \(\omega^{g(a,\beta)}\). Consequently all proper closed sets have rank \(<K\), giving the upper bound.

For the lower bound again there are two independent operations. For a proper nonempty closed \(E\), \(c\notin E\), and \(\mu=\omega^\beta\), use the subspace of words
\[
   w_1c\, w_2c\,\cdots w_nc,\qquad w_i\in E^{<\mu}.
\]
It realizes every closed rectangle of \((E^{<\mu})^n\) as a pullback of a closed set: replace each coordinate by its closed condition \(L_i\), and the explicit \(c\) by \(C?\), with \(C=\overline{\{c\}}\); the resulting concatenation is closed as a finite union of permitted products. Since the literal \(n\) occurrences of \(c\) must occupy the \(n\) optional slots, the pullback is exactly the desired rectangle. Every closed set of the finite product is a finite union of closed rectangles, by Noetherianity and the rectangle closed subbase. Taking closure of images therefore embeds the full product's closed lattice back into the ambient closed lattice. This proves
\(\|X^{<\mu}\|\ge K(\|E\|,\beta)^{\otimes n}\).
When \(\|E\|>1\), the supremum over \(n\) is \(\omega^{\omega^{g(\|E\|,\beta)+1}}\), giving the support terms by cofinality of proper closed ranks. The same construction with any nonempty proper \(E\), restricting the input to words on a single letter in it if necessary, gives the supremum of \((\omega^\beta)^{\otimes n}\), namely \(\omega^{\omega^{\ell(\beta)+1}}\). This uses the leading Cantor exponent of \(\beta\), and is the separate unary term in \(g\).

For the length operation, suppose \(\nu=\omega^\gamma<\mu\) with \(\gamma\ge1\). The exact-length \(\nu\) subspace has stature at least \(K(a,\gamma)\). One direct proof chooses \(b,c\in X\) with \(c\notin\overline{\{b\}}\) (possible since \(a>1\)) and maps a short word \(w\) to \(wc b^\nu\). For any closed set \(L\) of short words, its membership pulls back from the closed product \(L C? (\overline{\{b\}})^{\le\nu}\). The last \(c\) cannot be in the tail factor; whether it is taken by the optional slot or by the first factor, \(w\) belongs to \(L\) exactly when the test succeeds. Concatenate \(n\) words of exact length \(\nu\) to a word of length \(\nu n<\mu\). A closed rectangle of \((X^\nu)^n\) lifts to a product of its closed-coordinate lifts from \(X^{\le\nu}\). Each factor there has length \(\le\nu\), so to obtain total length exactly \(\nu n\) all \(n\) lengths must equal \(\nu\), and all cuts are forced. Thus the same closed-lattice reflection gives a lower bound \(K(a,\gamma)^{\otimes n}\). Its supremum yields \(\omega^{\omega^{g(a,\gamma)+1}}\). Finally, the old finite-word stature \(K(a,1)\) gives the \(a'\) term by subspace monotonicity. Taking the supremum proves the lower bound and completes (1)–(2).

## 5. Checks and examples

For a finite \(T_0\) alphabet with \(k\) points, \(a=k\). The recursions reduce to
\[
 f(k,\beta)=\beta+(k-1),\qquad
 g(k,\beta)=\beta^\circ+(k-2)\quad(k\ge2).
\]
For \(f\) this follows by the support successor and continuity in the length argument, with \(f(1,\beta)=\beta\). For \(g(2,\beta)\), at a critical \(\beta\) one has \(\ell(\beta)=\beta\), giving the extra successor; at a noncritical limit the length terms approach \(\beta\) and the unary term is at most \(\beta\). At each successor \(\beta=\gamma+1>1\), \(\beta^\circ=\gamma^\circ+1\), and the previous length term attains it. The higher finite alphabet sizes follow by the support term and the same length comparisons. Thus at \(k=2,\beta=\epsilon_0\), the strict stature is \(\omega^{\omega^{\epsilon_0+1}}\); omitting the epsilon correction would give merely the unary stature \(\epsilon_0\), contradicting the separator-product lower bound. If \(N\) is the number of alphabet lower sets, (2) gives \(K(N-1)+1\) at the inclusive bound and \(K(N-2)+1\) at the exact length.

For a worked infinite alphabet take \(X=\omega\) with its Alexandroff order and \(\beta=2\). Here \(a=a'=a^\circ=\omega\). The proper supports have finite stature, and the length term at \(\gamma=1\) gives \(f(\omega,2)=g(\omega,2)=\omega+1\). Hence the strict space has reduced rank \(\omega^{\omega+1}\) and stature \(K=\omega^{\omega^{\omega+1}}\). The lower-Vietoris Hoare space is the chain of finite initial segments and its single infinite top; its closed sets are its finite initial chains and the whole space, giving stature \(\omega\), also after deleting the empty subset. Its top order rank is \(\omega\) in both cases. Both the inclusive and exact-length spaces therefore have stature \(K\omega\) and reduced rank \(\omega^{\omega+1}+\omega\).

No assertion is made about maximal order types for actual transfinite subword embedding, or about tree spaces. A targeted priority search under the literal §11 question and exact transfinite regular ranks found no later exact treatment; the earlier regular-topology theorem and finite-/infinite-word inputs are cited at their exact scope.
