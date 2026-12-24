# P-partitions distinguish all signed rooted trees

**Theorem.** Let \(P,Q\) be finite nonempty posets, each with a unique minimal element and an undirected Hasse diagram that is a tree. Give every cover a weak or strict sign, with no restriction on the signs at a branching vertex. If their labeled \(P\)-partition series agree, then there is a poset isomorphism preserving the signs of the covers. In fact, proportionality over \(\mathbb Q^\times\) suffices, and the scalar is then one.

This is precisely [Aval–Djenabou–McNamara, Conjecture 1.3](https://www.numdam.org/item/10.5802/alco.273.pdf#page=4), posed in their 2022 preprint and 2023 published paper. Their §2.2 defines labeled-poset isomorphism to preserve weak/strict covers, not the individual numeric labels. Theorem 4.4 there covers fair rooted trees, where each parent has all its outgoing edges weak or all strict. [Hasebe–Tsujie, Theorem 1.3](https://arxiv.org/abs/1610.03908) covers the all-weak and equivalent all-strict case. Their Problem 6.2 gave a broader inspiration for introducing signs; their distinct Problem 6.1, and ADM Conjectures 1.1–1.2 on arbitrarily oriented trees, are not answered here.

## 1. A signed tree enumerator is indecomposable

Write \(A=\operatorname{QSym}_{\mathbb Q}\), with its usual nonnegative total-degree grading \(A_0=\mathbb Q\), and let \(I=\bigoplus_{d>0}A_d\). We use two established facts: \(A\) is a unique factorization domain (e.g. localize the integral result in [Lam–Pylyavskyy, Corollary 8.6](https://arxiv.org/pdf/math/0609249#page=20) at nonzero integers), and \(K_R\notin I^2\) for a nonempty connected naturally labeled poset \(R\). For the latter see the sentence immediately after [Liu–Weselcouch, Theorem 4.19](https://arxiv.org/pdf/1903.00551v2#page=19), which gives nonmembership in the span of homogeneous reducibles, not just irreducibility. Equivalently, their proof projects to the smallest nonzero type-I power-sum length and evaluates \(\widetilde\eta\): length is a grading, hence \(I^2\) is homogeneous for it, \(\widetilde\eta\) kills \(I^2\) by Lemma 3.1, and on that component of \(K_R\) it is positive by Theorem 4.17 and Lemma 4.15.

Let \(T\) be any labeled poset with undirected Hasse diagram a tree, not necessarily rooted, and let \(S\) be its strict covers. The \((T,\omega)\)-partition conditions can be checked just on covers: a saturated chain with endpoint labels reversed has at least one descending label edge, which already enforces strictness between those endpoints. Conversely, every abstract edge-sign choice on a tree is realizable by labels, by topologically sorting the orientation that keeps the weak arrows and reverses the strict ones.

At a strict cover \(u<v\), expand the indicator
\[
 \mathbf 1_{f(u)<f(v)}=1-\mathbf 1_{f(v)\le f(u)}.
\]
For \(B\subseteq S\), keep the weak covers, retain and reverse the arrows in \(B\), and omit \(S\setminus B\). Let \(R_B\) be the transitive closure of this directed forest, with all inequalities weak. It is an acyclic directed graph (indeed, its arrows increase the original labeling), so it is an ordinary naturally labeled poset after assigning a natural labeling. Its weak series imposes just the retained inequalities, as transitive inequalities follow from them. Expanding the product of the indicators, coefficientwise, gives
\[
 K_T=\sum_{B\subseteq S}(-1)^{|B|}K_{R_B}. \tag{1}
\]
For every proper \(B\), deletion disconnects the undirected tree. Transitive closure cannot join its components, and \(K_{R_B}\) is therefore a product of at least two positive-degree factors, one from each nonempty component. In contrast, for \(B=S\), all edges remain; \(R_S\) is connected. Thus
\[
 [K_T]=(-1)^{|S|}[K_{R_S}]\neq0
 \qquad\text{in }I/I^2. \tag{2}
\]
Every factor of a nonzero homogeneous element of a graded domain is homogeneous: the lowest and highest component degrees in a product add and both are nonzero. Hence any nontrivial factorization of \(K_T\) over \(A\) would put it in \(I^2\). This proves its irreducibility. The one-vertex case also follows from (2).

For the integral formulation of [McNamara–Ward (2014), Questions 7.2–7.3](https://www.unix.bucknell.edu/~pm040/Papers/PpartitionEquality.pdf#page=22), the series of any labeled poset has a coefficient one: let \(j(v)\) be one plus the maximum number of strict covers on any directed cover path ending at \(v\), with the empty path allowed. This is a legal coloring and is pointwise below every legal coloring, by the cover inequalities. Another coloring with the same monomial would have the same sum of color indices, hence be equal to \(j\). Thus \(K_T\) is primitive over the integers, so rational irreducibility also proves irreducibility in integral QSym. [Lam–Pylyavskyy, Theorem 8.1](https://arxiv.org/pdf/math/0609249#page=18) places factors of a quasisymmetric series in QSym even if they were initially allowed to be arbitrary bounded-degree integral series. This answers these questions within the Hasse-tree class only.

## 2. Read each root branch from a polynomial with a new first variable

Use an ordered tail alphabet \(X=(x_1,x_2,\ldots)\) and insert a new first variable \(z\), giving \((z,X)\). For \(F\in A\), the expression \(F(z,X)\) lies in \(A[z]\): for each power of \(z\) its coefficient is quasisymmetric on the ordered tail, and total degree is bounded. It specializes at \(z=0\) to \(F(X)\).

The unique minimal element of a finite poset is its least element. In the present tree, the unique undirected path from the root \(r\) to any vertex is therefore an upward cover chain. Removing \(r\) gives one smaller signed rooted tree for each child and no constraints between branches. Let \(\mathcal W(T)\) and \(\mathcal S(T)\) be the multisets of child trees whose incident root edges are respectively weak and strict. For a coloring counted by \(K_T(z,X)\), using the new first value anywhere forces \(r\) to have that value. Conditional on this choice, exactly the weak children are permitted to use that value; a strict child and all its descendants are restricted to the tail. Thus
\[
 \frac{K_T(z,X)-K_T(X)}{z}
    =\prod_{U\in\mathcal W(T)}K_U(z,X)
       \prod_{V\in\mathcal S(T)}K_V(X)
    \quad\text{in }A[z]. \tag{3}
\]
Both products are empty for a single vertex.

All displayed factors on the right are irreducible in \(A[z]\). For a factor \(K_V(X)\) this follows from its irreducibility in \(A\) and additivity of the \(z\)-degree. For a factor \(K_U(z,X)\), give \(z\) degree one, so \(K_U(z,X)\) is homogeneous. In any factorization its two factors are homogeneous. Evaluating at \(z=0\) gives the nonzero irreducible \(K_U(X)\), so one factor specializes to a nonzero scalar. Because specialization preserves degree on surviving homogeneous terms, that factor itself has total degree zero and is a unit. Finally, every \(K_U(z,X)\) has positive \(z\)-degree: assign the smallest value to its root and use distinct increasing larger values on all other vertices in a linear extension. Thus \(z\)-dependence distinguishes the two types of factors even up to associates.

## 3. Reconstruction up to associates at every level

Induct on the common total degree and assume \(K_T(X)=cK_{T'}(X)\) for \(c\in\mathbb Q^\times\). Degree one is immediate. For greater degree, (3) gives proportional products in the UFD \(A[z]\). Match their irreducible factors up to associates, with multiplicity. The units are precisely the nonzero rationals. The corresponding factors are both \(z\)-dependent or both \(z\)-independent, so they come from incident edges of the same sign. In the weak case, evaluate the matched factors at \(z=0\); in the strict case, no specialization is needed. Either way the two child enumerators are proportional over \(\mathbb Q^\times\). By induction the children are isomorphic as signed rooted trees. Joining these isomorphisms at the roots gives a signed isomorphism of \(T,T'\), and their nonzero series are then equal, so \(c=1\). This proves the theorem. The same argument and unique factorization of the component series in \(A\) show that disjoint unions of these upward-rooted signed trees are distinguished as well.

**Priority check.** Original published Conjecture 1.3 and its isomorphism convention verified on pp. 597–598. Targeted searches through 18 December 2026 for arbitrary labeled / signed rooted trees, Aval–Djenabou–McNamara / Conjecture 1.3, and mixed weak/strict irreducibility found the original fair-tree theorem and neighboring natural-label work but no previous exact resolution. Direct default-branch code search in `1337isnot1337/solved-conjectures` and Kiwi found a prior-screen reference to ADM's separate §5.4 orientation multiset question, not this conjecture. This targeted check is not a claim of exhaustive bibliographic priority. Equation (1) is the elementary strict-edge cancellation previously used in our signed-cover-forest symmetry work; the use of the new first variable to distinguish the weak and strict root branches is the reconstruction step here.
