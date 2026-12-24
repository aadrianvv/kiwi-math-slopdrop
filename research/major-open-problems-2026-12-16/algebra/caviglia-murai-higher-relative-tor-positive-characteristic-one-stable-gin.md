# Caviglia–Murai’s higher relative-Tor bound in arbitrary characteristic with one stable generic initial ideal

This is a companion to the [opposite-stable relative-Tor basis](caviglia-murai-generic-relative-tor-opposite-stable-basis.md) and to the [affirmative lex part of Conca Question 6.2](conca-positive-characteristic-koszul-betti-lex-gin-question.md). It establishes a positive-characteristic extension of the **higher** indices, not of the characteristic-zero low-index conclusions.

**Theorem.** For homogeneous ideals A,B⊂S=k[x₁,…,x_n], in any characteristic, suppose either \(\operatorname{Gin}_{\rm lex}(A)\) is strongly stable or \(\operatorname{Gin}_{\rm oplex}(B)\) is oppositely strongly stable. For general g, all i≥2 and every d,
\[
 \dim_k\operatorname{Tor}^{S}_i(S/A,S/gB)_d
 \le \dim_k\operatorname{Tor}^{S}_i(S/A^{\rm lex},S/B^{\rm oplex})_d .
\]
In particular the original lex-gin hypothesis on B in [Caviglia–Murai Conjecture 1.5](https://www.cambridge.org/core/journals/nagoya-mathematical-journal/article/on-hilbert-functions-of-general-intersections-of-ideals/FC282CAAB602447CFDB5C731A655075B) suffices for i≥2 in every characteristic. The case where neither of these two gins is strongly stable in the indicated order is not asserted. For finite fields work over a generic extension of the base field as usual.

**Proof.** By symmetry of the generic relative Tor (replace g by g^{-1} and reverse the variable order if needed), it suffices to assume the stability condition on \(P=\operatorname{Gin}_{\rm oplex}(B)\). The single-factor version of Caviglia–Murai Proposition 2.5(i) bounds generic relative Tor for (A,B) by that for (A,P). Indeed fix an initial degeneration of a generic transform of B to P in that proposition, use constant weights for A, and first apply an independent general coordinate change to A. Its location relative to P is then generic, whereas the left side is already the generic relative minimum. The generic equalities in all degrees and the finitely many indices can be realized together by their Proposition 2.2.

For proper nonzero P filter the Eliahou–Kervaire resolution of \(gP\) tensored with \(S/A\) by its minimal generators v in the usual stable order with the variables reversed. The associated piece at v is the Koszul complex with coefficients in S/A on
\[
             g(x_{a(v)+1}),\ldots,g(x_n),
       \qquad a(v)=\min\{j:x_j\mid v\},
\]
shifted by deg v. This is because the generator-changing terms of the resolution differential use preceding generators, and the remaining same-generator part is exactly the Koszul differential. The dimension in homology of a finite filtered complex is at most the sum of the corresponding homology dimensions of its filtration pieces, by the long exact sequences. For i≥2, dimension shifting via \(0\to gP\to S\to S/gP\to0\) therefore bounds the left side for (A,P) by
\[
 \sum_{v\in\mathcal G(P)}
        \beta_{i-1,\ d-\deg v,\ n-a(v)}(S/A),
 \tag{1}
\]
where the displayed Koszul–Betti numbers are generic: all the indicated tails of the common generic ordered basis have the required property. Orders and extreme unit/zero ideals are harmless (the quotient Tor is then immediate). Apply the characteristic-free lex part of Conca Question 6.2 to each term, replacing A by \(L=A^{\rm lex}\).

For L this latter sum is exactly—not merely at most—the relative Tor of the opposed monomial pair (L,P). To see this, the ordinary stable Koszul cycle basis on the last n−a variables with coefficients in S/L is indexed in index i−1 by minimal generators u of L and (i−2)-subsets of \(\{a+1,\ldots,b(u)-1\}\), where \(b(u)=\max\{j:x_j\mid u\}>a\). The basis assertion follows by slicing on the exponents of the first a variables and applying the stable Koszul cycle construction to each slice. A slice generator using at least one last-block variable is globally minimal: if removing any other variable gave a monomial of L, strong stability could replace one largest x_{b(u)} of that smaller monomial by the removed variable and show that removing x_{b(u)} was possible in the same slice. This would contradict slice minimality. Thus (1) with L is the sum \(\sum_{u,v}\binom{b(u)-a(v)-1}{i-2}\), over a(v)<b(u) and \(\deg u+\deg v+i-2=d\). This is the exact opposite-stable relative Tor basis formula. Finally the generator-tail comparison in reversed variable order from the same theorem weakly raises the sum when P is replaced by \(P^{\rm oplex}=B^{\rm oplex}\).

**The low indices really do fail here.** In characteristic p the already printed example in [Caviglia–Murai Remark 3.6](https://s-murai.w.waseda.jp/papers/GeneralIntersection.pdf#page=9), A=(x^p,y^p), B=(y^p), has lex gin on B. In internal degree p, the generic intersection has dimension 1 since the degree-p spans of A are invariant under all coordinate changes by Frobenius, while the two opposite lex model ideals have zero intersection in that degree. The product terms have minimum degree 2p, so this violates the bound in both Tor₀ and Tor₁. The i≥2 threshold in this extension is therefore essential.
