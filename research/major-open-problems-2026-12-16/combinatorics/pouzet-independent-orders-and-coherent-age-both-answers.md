# Pouzet's two ordinary WQO ordering questions have opposite answers

[Pouzet, ALGOS 2020, slide 28](https://algos2020.loria.fr/wp-content/uploads/2020/08/openprob-27-18h-maurice-pouzet.pdf#page=28) asks whether ordinary WQO is preserved by adding linear orders, in two senses. Independent orders on the finite isomorphism types **always suffice**. One coherent order on the whole structure **need not exist**, already for a graph. [Slide 29](https://algos2020.loria.fr/wp-content/uploads/2020/08/openprob-27-18h-maurice-pouzet.pdf#page=29) explicitly distinguishes the nonhereditary issue. These are ordinary WQO assertions, not a simultaneous ordering for all vertex-label WQOs. The latter is a different question discussed by [Dumas–Lopez, Theorems 4–5](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.LICS.2026.38). Searches on the literal 2020 formulation and ordinary orderability did not locate the following general independent-order argument or the coherent counterexample.

## 1. A finite-fibre selection lemma for WQOs

**Lemma.** Let \(P\) be a countable WQO poset and let \(p:Q\to P\) be an order-preserving surjection with finite fibres. Assume the restriction property: whenever \(x\le p(b)\) with \(b\in Q\), some \(a\le b\) satisfies \(p(a)=x\). Then \(p\) has a section whose image is WQO. More generally one can select inside any prescribed lower subset of \(Q\) that still projects onto \(P\).

The section is a set-theoretic choice, not necessarily an order-preserving map. We prove the assertion for every such lift by induction on the lower subsets of a given \(P\). This induction is well founded: if \(P_0\supsetneq P_1\supsetneq\cdots\) are lower subsets, choose \(x_i\in P_i\setminus P_{i+1}\); then \(x_i\not\le x_j\) for \(i<j\), since \(x_j\in P_{i+1}\). If we restrict the domain to any given lower subset that projects onto \(P\), the restriction property survives, so it suffices to start with \(Q\) itself.

If \(P\) is not directed, choose \(x,y\) with no common upper bound in \(P\). The proper lower subsets \(P\setminus\uparrow x\) and \(P\setminus\uparrow y\) cover \(P\). Apply induction to the restricted lifts and choose from the union of their WQO sections; a subset of a finite union of WQOs is WQO. If \(P\) has a greatest element \(z\), apply induction to the proper lower subset \(P\setminus\{z\}\) and add any one lift of \(z\). The empty and finite cases cause no difficulty.

Now suppose \(P\) is directed with no greatest element. By countability and directedness there is an increasing cofinal sequence \(w_0<w_1<\cdots\) in \(P\). One may obtain it by repeatedly taking a common upper bound with the next enumerated element, and then a strict enlargement if necessary, since a maximal element of a directed poset would be greatest. For notation allow the level \(-1\) if an element dominates none of the \(w_t\)'s.

Choose an inclusion-minimal lower subset \(Q_*\subseteq Q\) still projecting onto \(P\). Such a subset exists by Zorn's lemma: the intersection of a decreasing chain still projects onto \(P\), because the chain meets each finite fibre in nested nonempty subsets. Its minimality gives the following **unavoidability property**:
\[
 \text{For every }a\in Q_*,\ \text{some }x(a)\in P
 \text{ satisfies } a\le b\quad\text{for all }b\in Q_*\cap p^{-1}(x(a)).
 \tag{1}
\]
Otherwise \(Q_*\setminus\uparrow a\) would be a strictly smaller lower subset still projecting onto \(P\). This witness also works at every \(y\ge x(a)\): the restriction property gives a lift \(b'\le b\) of \(x(a)\) below any lift \(b\) of \(y\) in \(Q_*\), and \(b'\in Q_*\) by downward closure.

For \(x\in P\), let \(t(x)\) be the largest \(t\) with \(w_t\le x\), or \(-1\) if there is none. It is finite, since no \(x\) dominates a cofinal chain without being greatest. For each fixed \(t\ge-1\) let
\[
 P_t=P\setminus\uparrow w_{t+1}.
\]
It is a proper lower subset, and all elements of level \(t\) belong to it. By induction the lift \(Q_*\cap p^{-1}(P_t)\to P_t\) has a WQO section. Define the final section at each \(x\) by using the section for \(P_{t(x)}\).

Given an infinite sequence of selected lifts, if their levels are bounded, some fixed level occurs infinitely often and its defining WQO section gives a forward comparison. If the levels are unbounded, take the first lift \(a\). By cofinality choose \(w_T\ge x(a)\). Some later element is above \(w_T\), and its selected lift lies above \(a\) by (1). This proves the lemma.

## 2. Independent orders always work

Take \(P\) to be the finite isomorphism types of the hereditary class \(\mathcal C\), ordered by induced embeddings. It is a poset (same-size embeddings are isomorphisms), and countable because for every size its pairwise nonisomorphic members are an antichain, hence finite under WQO. In particular no restriction on the arities of the original relational signature is needed. Take \(Q\) to be all linear orders on these types, or the types in any specified hereditary ordered expansion projecting onto \(\mathcal C\). Forgetting the order has finite fibres. Restricting the target order to the image of an induced copy verifies the restriction property, including when a specified hereditary expansion is used. The lemma gives the desired ordinary WQO of one ordered representative per finite type. Transport the chosen order by an isomorphism to a representative on any desired vertex set; only the ordered isomorphism types matter. This answers slide 28(1) affirmatively, even with arbitrary prescribed hereditary admissibility constraints on the ordered lifts.

## 3. A coherent order can be impossible in every realization of the age

Use the single countable graph \(R_0\) from the [WQO superexponential-profile construction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/wqo-superexponential-profile/PROOF.md), with \(\eta(n)=(\log(n+2))^{-1/2}\). Its ordinary age \(\mathcal C\) is WQO and its unlabelled profile \(p_{\mathcal C}(n)\) grows faster than \(c^n\) for each fixed \(c\). If a hereditary WQO class \(\mathcal D\) of ordered graphs projected onto \(\mathcal C\), it would have exponential profile by the [hereditary ordered WQO theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/dot-research/research/major-open-problems-2026-12-16/logic/ordered-induced-wqo-bounded-twin-width.md), using [Twin-width IV, Theorems 38 and 55](https://arxiv.org/pdf/2102.03117#page=31). The surjection on \(n\)-vertex isomorphism types gives \(p_{\mathcal C}(n)\le p_{\mathcal D}(n)\), a contradiction.

For every realization \(R\) of this age and any order \(<\) on its actual domain, \(\operatorname{Age}(R,<)\) is a hereditary ordered expansion projecting onto \(\mathcal C\). Thus it is not WQO, answering slide 28(2) negatively. Nevertheless §2 supplies an independent WQO order choice for this very age. Its hereditary closure, or that of *any* covering ordered selection for this age, cannot be WQO. The two questions therefore differ even on the same underlying age.