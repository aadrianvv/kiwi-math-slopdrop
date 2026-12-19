# Caviglia–Murai’s generic relative Tor conjecture, with the higher bounds for arbitrary pairs

**Theorem.** Let S=k[x₁,…,x_n] be standard graded with char k=0, and let A,B be homogeneous ideals. Write A^lex and B^oplex for the lex-segment ideals with their respective Hilbert functions, in the orders x₁>⋯>x_n and x_n>⋯>x₁ respectively. For a general linear change of coordinates g, for every i≥2 and every d,
\[
 \dim_k\operatorname{Tor}^{S}_i(S/A,S/gB)_d
 \le \dim_k\operatorname{Tor}^{S}_i(S/A^{\rm lex},S/B^{\rm oplex})_d.
 \tag{1}
\]
There is no hypothesis on either generic initial ideal for i≥2. With the hypothesis that \(\operatorname{Gin}_{\rm lex}(B)\) is lex-segment, the two lower indices i=0,1 were already proved by Caviglia–Murai, so (1) settles their complete [Conjecture 1.5, 2013 preprint / 2016 Nagoya Math. J. p. 63](https://www.cambridge.org/core/journals/nagoya-mathematical-journal/article/on-hilbert-functions-of-general-intersections-of-ideals/FC282CAAB602447CFDB5C731A655075B). Their Theorem 2.7 and Lemma 3.1 are also used explicitly below. Theorem 2.7 alone compares with the two gins, not the two lex ideals. A targeted search for the conjecture, higher relative Tor and the opposing-stable formula below did not locate an exact later proof. The previous i=0,1 clauses and linear-ideal case (cf. their p. 63) are not claimed as new.

## 1. An exact relative Tor basis in opposite stable positions

For a monomial u of positive degree write b(u) for the largest variable index dividing u, and a(u) for the smallest. An ideal I is stable if the largest-index variable in any of its monomials can be replaced by any lower-index variable, remaining in I. An ideal P is oppositely stable if the smallest variable can be replaced by any higher-index variable. Strong stability implies stability; use the weaker condition for the following calculation. Let \(\mathcal G(I)\) denote minimal monomial generators. For every field, the multigraded k-vector space \(\operatorname{Tor}_i^S(S/I,S/P)\), i≥2, has a basis indexed by triples
\[
 u\in\mathcal G(I),\qquad v\in\mathcal G(P),\qquad
 E\subseteq\{a(v)+1,\ldots,b(u)-1\},\quad |E|=i-2,\quad a(v)<b(u).
 \tag{2}
\]
The degree monomial is \(uv\prod_{j\in E}x_j\). Hence its total degree-d dimension is
\[
 \sum_{\substack{u\in\mathcal G(I),\,v\in\mathcal G(P)\\
                   \deg u+\deg v+i-2=d\\ a(v)<b(u)}}
       \binom{b(u)-a(v)-1}{i-2}. \tag{3}
\]
Take I,P proper and nonzero; if either is zero or the unit ideal the quotient Tor statement is immediate.

**The initial-variable Koszul complex of P.** For a cutoff k₀, let \(K_{\le k_0}(P)\) be the Koszul complex on x₁,…,x_{k₀} with coefficients in P. For each v∈\(\mathcal G(P)\) with a=a(v)≤k₀ and each E⊂{a+1,…,k₀} with |E|=q, it has the cycle
\[
 z(v,E)=\partial\big((v/x_a)e_{\{a\}\cup E}\big) \quad\text{in homological degree }q.
 \tag{4}
\]
The boundary on the right is formed in the complex with S coefficients. Every coefficient lies in P by opposite stability. These cycles give a basis of Koszul homology, except that in degree zero there are also the monomials of P supported wholly on x_{k₀+1},…,x_n. Here is a proof. Fixing exponents of the last n−k₀ variables splits the Koszul complex into the usual Koszul complexes of opposite stable ideals Q in the first k₀ variables, with a shift. A slice Q may be zero or the entire polynomial ring, which gives respectively no homology or the indicated extra degree-zero monomial. In all other slices, a minimal monomial v in that slice, including the fixed tail exponents, has a(v)≤k₀ and v/x_{a(v)}∉P. It is then also globally minimal in P: if any other v/x_j belonged to P, opposite stability applied to its smallest index a(v)<j would give v/x_{a(v)}∈P. Conversely each global minimal monomial with a(v)≤k₀ is minimal in its slice. The usual [Eliahou–Kervaire theorem](https://doi.org/10.1016/0021-8693(90)90237-I) for each reversed slice gives the number of degree-q homology classes as the number of pairs (v,E) above (with the specified shifts). To see that the cycles (4) are independent, their coefficient v in exterior slot E is not the coefficient of a boundary since v is minimal in the slice. Nor can that slot and coefficient arise in a different displayed cycle: its distinguished term would require the same pair, while a nondistinguished term retains the smallest index a′ of its own generator in its exterior slot and has coefficient of smallest variable index ≥a′. That contradicts \(\min E>a(v)\) at the distinguished coefficient v. For E empty only a distinguished term is possible. This proves the claimed basis.

**Lifting through the full resolution.** Let F be the Eliahou–Kervaire free resolution of I, with generators e(u,D) for D⊂{1,…,b(u)−1}. The canonical decomposition of a monomial w∈I is \(w=g_I(w)\cdot c\) where \(g_I(w)\) is a minimal generator and \(b(g_I(w))\le\min(c)\). Thus \(g_I(w)\) is a prefix of the sorted multiset of variable indices of w. The differential on e(u,D) is the alternating sum over j∈D of
\[
 x_j e(u,D\setminus\{j\})-
 \frac{x_j u}{g_I(x_j u)}\, e(g_I(x_j u),D\setminus\{j\}),
 \tag{5}
\]
where a nonadmissible second symbol is zero. Order minimal generators by increasing degree, then decreasing lexicographic order. Every nonzero second term uses a preceding generator: \(g_I(x_j u)\) has degree ≤deg u since x_j u is not minimal, and if equal it is obtained by replacing a copy of x_{b(u)} with x_j, j<b(u). Moreover the monomial coefficient in any second term is always divisible by x_{b(u)}: the nonempty suffix of this canonical factorization includes a variable of largest index in x_j u.

Tensor F with P, and filter it by its summands in that generator order. The piece at u is precisely \(K_{\le b(u)-1}(P)\) shifted by the multidegree of u. Every class of this piece lifts to a cycle of the filtered complex at u. The pure-tail classes in homological degree zero lift as \(v e(u,\varnothing)\). For (4), form instead the full boundary
\[
     \partial_F\big((v/x_a)e(u,\{a\}\cup E)\big).
 \tag{6}
\]
It is formed over S but actually belongs to the filtered complex with P coefficients: each first term multiplies v/x_a by a variable x_j with j≥a, and each second coefficient contains x_{b(u)} with b(u)>a. These send v/x_a into P by opposite stability. The boundary (6) is a cycle and projects onto (4). Thus the homology of each filtration piece is covered by actual lifted cycles. In each successive long exact sequence the connecting maps vanish, so the lifts together give a multigraded k-basis of \(\operatorname{Tor}_q^S(I,P)\) for q≥0, with precisely the pure-tail extras at q=0.

**Shifting to quotient modules.** For i≥3, the two ideal-to-quotient short exact sequences give \(\operatorname{Tor}_i(S/I,S/P)\simeq\operatorname{Tor}_{i-2}(I,P)\). For i=2 they identify it with the kernel of multiplication \(I\otimes_S P\to IP\). The lifts (6) at q=0 have zero product, since they are full resolution boundaries before restricting coefficients. The pure-tail extras map bijectively to the monomial basis of IP. Indeed any monomial in IP has a factorization fg with f∈I and g∈P. While b(f)>a(g), swap one largest index from f with one smallest from g. Stability keeps both factors in their ideals, and the sum of indices in f strictly decreases. Once sorted, replace f by its canonical minimal generator u, transferring its suffix to g. This gives a sorted split with u minimal and \(\min g\ge b(u)\). Such a prefix u is unique: any two prefixes of the same sorted multiset are comparable by divisibility and both are minimal generators. This is the reflected version of Caviglia–Murai Lemma 3.3. We obtain (2) also at i=2. The calculation does not assume characteristic zero.

## 2. Generator-tail dominance and the comparison

Now I is *strongly* stable, L=I^lex, and \(p_{\le t}(I_s)\) counts degree-s monomials in I with largest variable index ≤t, with \(p_{\le0}=0\) (use the trivial convention for degree zero and proper ideals). By [Caviglia–Murai Lemma 3.1](https://s-murai.w.waseda.jp/papers/GeneralIntersection.pdf#page=8), \(p_{\le t}(I_s)\ge p_{\le t}(L_s)\) for all t,s: the monomials in the first t variables form an initial reverse-lex block, and the ordered revlex list of I termwise dominates that of L. Let \(G_{>t}(I_s)\) count its minimal degree-s generators of largest index >t. The nonminimal monomials of I_s are S₁ I_{s−1}; those with largest variable index j are in bijection with the monomials counted by \(p_{\le j}(I_{s-1})\), via removing (and then restoring) one x_j. For the forward direction, if a different variable was known to be removable, stability of I_{s−1} permits removing the largest instead. Subtracting these nonminimal counts and using equality of the total degree-s sizes for I and L gives
\[
 G_{>t}(L_s)-G_{>t}(I_s)=
 p_{\le t}(I_s)-p_{\le t}(L_s)
 +\sum_{j>t}\big(p_{\le j}(I_{s-1})-p_{\le j}(L_{s-1})\big)\ge0. \tag{7}
\]
Thus, at each fixed generator degree, every nonnegative nondecreasing function of the largest variable index sums to at least as much on the lex generators. This follows by telescoping the function into nonnegative multiples of the tail indicators.

Fix i≥2 and d. For each generator v of P, (3) uses exactly one degree of generators of I, and weights them by the nonnegative nondecreasing function
\[
  b\longmapsto {\bf1}_{b>a(v)}\binom{b-a(v)-1}{i-2}.
\]
Thus replacing I by I^lex weakly increases (3). By reflecting variable order, if P is oppositely strongly stable, replacing P next by P^oplex also weakly increases (3): the weights in the smallest index a(v) are nonincreasing, hence nondecreasing in the largest index after reflection.

Finally, [Caviglia–Murai, Theorem 2.7(i)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/FC282CAAB602447CFDB5C731A655075B/S0027763016000106a.pdf/div-class-title-on-hilbert-functions-of-general-intersections-of-ideals-div.pdf#page=8) bounds the generic Tor dimensions of arbitrary A,B by those of \(\operatorname{Gin}_{\rm lex}(A),\operatorname{Gin}_{\rm oplex}(B)\). In characteristic zero these are strongly and oppositely strongly stable, respectively. Their Hilbert functions are those of A,B. Proposition 2.2 gives a nonempty open set valid for all internal degrees at each index, and there are only n+1 potentially nonzero indices, so a single open set suffices. Applying (7) twice proves (1), including the exact earlier statement after adding the already known i=0,1 results under their stated hypothesis. Sharpness as a bound at fixed Hilbert functions follows by taking the two lex ideals in opposite positions: on the open upper-triangular times lower-triangular factorization cell, a coordinate change can be absorbed in the two stabilizers, so the generic Tor dimensions equal those of the displayed opposite pair.

The threshold (i\ge2) cannot be lowered without restoring a hypothesis. In the authors' [Remark 3.6](https://s-murai.w.waseda.jp/papers/GeneralIntersection.pdf#page=9), the degree-three intersections have dimensions one for the original generic pair and zero for the opposite lex pair, while both product ideals have minimum degree five. The identities for `Tor_0` and `Tor_1` recalled in their Remark 3.8 make this published example a counterexample to removing the hypothesis at either lower index.
