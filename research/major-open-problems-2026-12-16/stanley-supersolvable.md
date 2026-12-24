# Stanley's pure O-sequence conjecture for supersolvable matroids

Research manuscript, 17 December 2026. **Theorem.** The independence \(h\)-vector of every finite supersolvable matroid is a pure O-sequence. In particular this holds for the cycle matroid of every chordal graph. The proof in fact constructs, for every coloopless matroid in the class, pure monomial order ideals for *all flat contractions*, with the ideals nested under flat inclusion.

A finite matroid is supersolvable when its lattice of flats has a maximal chain of modular flats. This is the standard sense of [Stanley, Supersolvable lattices (1972), Corollary 2.3 and Proposition 2.8](https://math.mit.edu/~rstan/pubs/pubfiles/11.pdf), establishing also the chordal graph equivalence in the graphic case. No realizability is assumed. The construction also works whenever a loopless coloopless matroid has a descending chain of coloopless modular hyperplane restrictions ending in a coloopless paving matroid. This is not a solution for unrestricted matroids. A focused priority screen found the characteristic-polynomial/broken-circuit results for supersolvable matroids, not the following assertion about the **independence** \(h\)-vector. Existing coned, biconed, triconed, graphic low-corank, cographic and other special cases overlap but are not asserted new here.

A direct precedent for using nested ideals across a flat is [Cinna Davis's dense-flat construction](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/flat/), §1. It obtains inclusions from compressed coefficient inequalities under high cogirth or density and uses a separate outside-rank construction. Here modularity and the explicit squarefree/repeated-slot codes produce nesting for the *ordinary* \(h\)-vectors of all flat contractions, with no density assumption.

For comparison, [Oh, Relaxed coparking functions and Stanley’s conjecture, arXiv:2609.17446v2](https://arxiv.org/abs/2609.17446), Theorems 4.10 and 6.1 and §6, gives a conditional construction and verifies particular families, not a general supersolvable or chordal theorem. [Peng–Wu, arXiv:2612.01255](https://arxiv.org/abs/2612.01255) covers matroid rank five. These overlaps do not establish priority; the broader modular-flag statement is what is proved here.

[Exact computational replays](stanley-supersolvable-replay.md) provide additional checks, not hypotheses of the theorem.

## 1. Conventions and nesting invariant

Write
\[
 H_Q(z)=\sum_{A\in\mathcal I(Q)}z^{|A|}(1-z)^{r(Q)-|A|}.
\]
Loops make no change; a coloop also makes no change to the polynomial after deleting it (sum the factors \(1-z,z\)). We keep or omit trailing zeros accordingly. If \(Q\) has no coloops, every contraction has no coloops: for an element \(e\) outside the contracted set, a basis of that set extends to a basis of \(Q\setminus e\) of full rank.

Say a loopless coloopless matroid \(Q\) has **nested contraction ideals** if on one common variable set it has a divisor-closed monomial family \(\mathcal U_F\) for each flat \(F\), pure of degree \(r(Q/F)\), with generating polynomial \(H_{Q/F}\), and
\[
                  F\subseteq F'\ \Longrightarrow\ \mathcal U_{F'}\subseteq\mathcal U_F .
\]
Unused variables are allowed in individual families. At a full contraction the family is \(\{1\}\). Rank-two coloopless simple matroids have the property: they are \(U_{2,s}\), and one uses all monomials of degree at most two, one, or zero in the same \(s-2\) variables, according to the rank of the contraction. Equivalently, any coloopless paving matroid is a base case by the paving theorem of [Merino–Noble–Ramírez-Ibáñez–Villarroel-Flores](https://arxiv.org/abs/1008.2031). For details, each loopless flat contraction is paving: a flat of rank at most \(r-2\) is independent and contracting it preserves the minimum circuit-size inequality; rank-one and rank-zero contractions are immediate. For a flat \(F\) use the first \(k_F=|E|-|F|-(r-r(F))\) variables, and any pure realization there. Every degree smaller than the contraction rank is the full monomial layer, since all sets of fewer than that many elements are independent and hence the lower \(h\)-entries agree with the uniform matroid. If \(F\subsetneq F'\), then \(k_{F'}\le k_F\) by nullity monotonicity and the top degree drops at least one, so inclusion is automatic. This base case is not used to infer new paving results.

## 2. A modular rank identity and private monomials

Let \(M\) be loopless and coloopless, \(H\) a modular hyperplane, and \(N=M|H\). Assume \(N\) loopless and coloopless and supplied with nested contraction ideals \(\mathcal U\). Write \(O=E(M)\setminus H\), choose \(a_0\in O\), and order \(O\setminus\{a_0\}\). There are at least two outside elements since otherwise the only one is a coloop. Add a private variable \(x_a\) for each \(a\in O\setminus\{a_0\}\), disjoint from the boundary variables of \(\mathcal U\).

Use \(\operatorname{cl}\) for closure in \(M\), \(\operatorname{cl}_H\) for closure in \(N\), and \(F_A=\operatorname{cl}(A)\cap H\). For any set \(A\) and any flat \(D\) of \(N\) containing \(F_A\),
\[
 \operatorname{cl}(A\cup D)\cap H=D,\qquad
 r(A\cup D)=r(A)+r_N(D)-r_N(F_A).                 \tag{1}
\]
To prove it compare the modular equalities for \(X=\operatorname{cl}(A)\) and \(Y=\operatorname{cl}(A\cup D)\). They have the same join with \(H\), so \(r(Y)-r(X)=r_N(Y\cap H)-r_N(F_A)\). Submodularity for \(X,D\) gives the upper bound \(r(Y)-r(X)\le r_N(D)-r_N(F_A)\). Since \(Y\cap H\supseteq D\), equality and the closure assertion follow. For arbitrary \(B\subset H\) use \(D=\operatorname{cl}_H(F_A\cup B)\), which lies inside \(\operatorname{cl}(A\cup B)\), so (1) also computes \(r(A\cup B)\). As \(H\) is a hyperplane, for any nonempty \(A\subseteq O\) the modular equality gives \(r(A)=1+r_N(F_A)\).

For a subset \(A\subseteq O\) of size at least two define \(\mu_A\) by
\[
 \mu_A=\begin{cases}
 \prod_{a\in A}x_a,&a_0\notin A,\\
 x_{\min(A\setminus\{a_0\})}\prod_{a\in A\setminus\{a_0\}}x_a,&a_0\in A.
 \end{cases}
\]
Use \(1\) for the empty set and \(x_a\) for each singleton \(a\ne a_0\); the singleton \(\{a_0\}\) is deliberately not separately coded. These monomials are distinct. A squarefree divisor decodes to its literal support; a nonsquarefree divisor retains the repeated least element, so it decodes to its support together with \(a_0\). Thus every divisor decodes to a subset of the original set.

## 3. Ideals for inside flats

For a flat \(F\subseteq H\) of \(M\), take all products
\[
 \mu_A\,u,\qquad A\subseteq O\text{ independent in }M/F,\quad
 A\ne\{a_0\},\quad
 u\in\mathcal U_{D(F,A)},\quad
 D(F,A)=\operatorname{cl}_H(F\cup F_A).             \tag{2}
\]
Here \(D(F,A)=\operatorname{cl}(F\cup A)\cap H\) by (1). Indeed the closure can be computed using \(D=\operatorname{cl}_H(F\cup F_A)\), and \(D\subseteq\operatorname{cl}(F\cup A)\). If \(A\ne\varnothing\) is independent in \(M/F\), then \(r_N(D(F,A))-r_N(F)=|A|-1\), by the hyperplane modular equality applied to \(\operatorname{cl}(A\cup F)\). For fixed such \(A\) the permitted independence choices in \(H\) are exactly the independent sets of \(N/D(F,A)\), by (1). The exponent of \(1-z\) in the \(h\)-transform splits with no left-over factor because
\[
               |A|+r(N/D(F,A))=r(M/F).
\]
The term for the empty set instead has the extra factor \(1-z\) times \(H_{N/F}\); every singleton outside is independent and gives \(zH_{N/F}\). Combining produces \((1+(|O|-1)z)H_{N/F}\), exactly the count in (2) obtained by omitting the singleton \(a_0\). This proves the \(h\)-polynomial identity. Downward closure follows because private division gives \(A'\subseteq A\) and the smaller boundary cut gives a larger ideal. Extend the boundary factor to top degree; if the private factor was \(1\), also multiply by any outside private singleton to reach total degree \(r(M/F)\). The resulting ideal is pure. Inclusion for two inside flats follows from monotonicity of independence under contraction and \(D(F,A)\subseteq D(F',A)\) for \(F\subseteq F'\).

## 4. Ideals for outside flats, and the alias rule

Let \(F\not\subseteq H\) be a flat. For every set \(J\subseteq O\setminus F\) independent in \(M/F\) put \(D(F,J)=\operatorname{cl}(F\cup J)\cap H\). The restriction of \(M/(F\cup J)\) to the remaining ground of \(H\) is \(N/D(F,J)\) up to loops; this is (1) applied to \(A=F\cup J\) and arbitrary further \(B\subseteq H\). Since \(F\cup J\) is not contained in \(H\), modularity gives \(r(F\cup J)=1+r_N(D(F,J))\). Independence counting therefore gives
\[
                H_{M/F}(z)=\sum_J z^{|J|}H_{N/D(F,J)}(z).              \tag{3}
\]
In particular each summand has top degree \(r(M/F)\).

To code \(J\), use the variable \(x_e\) for every \(e\in O\setminus F\) other than \(a_0\). If \(a_0\notin F\), use \(x_{b(F)}\) for \(a_0\), where \(b(F)=\min(O\cap F)\). This slot exists and is not otherwise used: \(b(F)\) lies in \(F\). If \(a_0\in F\), no alias is needed. Let \(\nu_F(J)\) be the product of those distinct variable names. Take all \(\nu_F(J)u\) with \(u\in\mathcal U_{D(F,J)}\). These families count (3), are divisor closed by subsets \(J'\subseteq J\), and are pure by extending \(u\) to top degree in its boundary ideal.

It remains to check nesting for \(F_1\subseteq F_2\) with \(F_2\) outside. Take a set \(J\) and its monomial from the \(F_2\) family.

* If \(a_0\notin J\), simply use \(J\) in \(F_1\). If \(F_1\) is inside it codes by the squarefree option, and otherwise by ordinary outside slots.
* If \(a_0\in J\), then \(a_0\notin F_2\). If \(F_1\) is outside and \(b(F_1)=b(F_2)\), keep \(J\) and the same alias.
* In the remaining case \(a_0\in J\), replace it by \(b(F_2)\). This point belongs to \(F_2\setminus F_1\): automatic if \(F_1\) is inside; otherwise, if it belonged to \(F_1\) it would be the least outside point there as well. The other members of \(J\) are independent over \(F_2\), hence over \(F_1\cup b(F_2)\), and \(b(F_2)\) itself raises rank over \(F_1\). Thus the replaced set is independent over \(F_1\). Its squarefree code is the same private monomial: if \(F_1\) is inside it does not contain \(a_0\), and if \(F_1\) is outside then \(b(F_2)\) is a genuine available slot different from its alias. No other member of \(J\) uses the alias slot of the smaller flat, which is an element of \(F_1\subseteq F_2\).

In every case the chosen set union \(F_1\) is contained in the original set union \(F_2\). Thus its boundary cut lies inside the old boundary cut, making the same boundary monomial allowed by the nesting invariant of \(N\). This proves the modular-hyperplane extension theorem.

## 5. Supersolvable induction and parallel elements

**Connectivity fact.** If \(M\) is simple connected of rank at least three, and \(H\) is a modular hyperplane, then \(N=M|H\) is connected. For distinct outside \(a,b\), the rank-two flat through them meets \(H\) in a unique point \(p_{ab}\) by modularity and simplicity. For any three outside points, if collinear their three directions coincide; otherwise the directions are distinct (coincidence for two pairs at a common outside point would identify their two lines) and form a circuit on a rank-two flat of \(H\), by modularity. All directions therefore lie in one matroid component \(C\) of \(N\): the pairs on the outside set connect by successive pairs sharing a point, and each such pair of pairs is in a triple. For two outside points there is just one direction.

For any nonempty independent outside \(A\), choose \(a\in A\). The points \(p_{ab}\) for \(b\in A\setminus a\) span \(F_A\) in \(N\): they are contained in it, and together with \(a\) span \(A\), so their rank is at least \(|A|-1=r_N(F_A)\). For dependent outside \(A\) take an independent basis, which has the same closure. Thus \(F_A\subseteq C\) for all outside \(A\) (the empty set has empty intersection with \(H\)). For a general set \(A\cup B\), \(A\subset O, B\subset H\), (1) gives when \(A\ne\varnothing\) the rank \(1+r_N(\operatorname{cl}_H(F_A\cup B))\); when \(A=\varnothing\) use \(r_N(B)\). Since \(F_A\subseteq C\), these ranks split additively across \(O\cup C\) and the other components of \(N\). Connectedness of \(M\) leaves no other component, proving the fact.

A connected simple supersolvable matroid of rank at least three has a modular hyperplane from its flag; its restriction is supersolvable by the initial subflag and is connected by the fact. Hence it is coloopless, and induction from rank two via §§2–4 gives nested contraction ideals. For direct sums use products on disjoint variables; component restrictions of a supersolvable matroid are supersolvable since its flat lattice is the product of the component lattices, and projection of a modular flag is a modular flag after removing repeats.

For parallel copies, let a loopless coloopless \(Q\) with nested contraction ideals be enlarged by genuine parallel copies. For any flat of the extension, use the underlying flat \(F\) of \(Q\), viewing remaining copies as parallel extensions of \(Q/F\). For each set \(J\) of remaining added copies whose projections \(\pi(J)\) are distinct and independent in \(Q/F\), take
\[
      \left(\prod_{e\in J}y_e\right) \mathcal U_{\operatorname{cl}_Q(F\cup\pi(J))}.
\]
Counting independent faces with those copies gives \(z^{|J|}H_{Q/\operatorname{cl}(F\cup\pi(J))}\), whose top degree is \(r(Q/F)\). Divisors shrink \(J\) and its closure, and nested flats keep the same \(J\) available in the smaller contraction with a smaller boundary closure. This proves the invariant for parallel extension. Simplification does not change the lattice of flats. A rank-one component of the simplification is handled separately after restoring copies: a genuine parallel class of size \(s\ge2\) has \(1+(s-1)z\) and the trivial full contraction, whereas a single coloop can be ignored in \(h\). Loops can also be ignored. This proves the stated theorem.

## 6. Scope witness and priority

One unbounded-rank chordal witness beyond the obvious graph cases is the fourth power \(P_n^4\) of a path (edges between labels with positive difference at most four), \(n\ge32\). It is chordal by the vertex order, contains \(K_6\) minus an edge and hence \(K_{3,3}\) and \(K_5\), and has no dominating set of three vertices because closed neighborhoods have size at most nine. Its corank is \(3n-9\). It is not cographic (nonplanar graphic matroid), nor a graphic positroid (it contains a graphic \(K_4\) restriction; see [Positroid envelopes and graphic positroids](https://escholarship.org/uc/item/6h09q7vq)). It is 4-vertex-connected and hence its matroid has no 2-sum separation. It is not a nontrivial truncation: preserve the dependence/independence in each consecutive \(K_5\) (rank four), whose overlaps span rank three; rank submodularity then limits an erection to \(n-1\).

The star complements at three pairwise nonadjacent internal vertices are proper cyclic hyperplanes with disjoint omitted stars. Indeed deleting one vertex leaves a connected graph with every edge in a triangle, since any edge of length at most four has at least three possible common neighbors in the path power when \(n\ge32\), and only one was removed. Thus even a weak half-weight choice on all three hyperplanes would require the three disjoint stars each to carry at least half the total, impossible. Cogirth is at most four (an end-star). Any rank-\(a\) restriction has at most \(8a\) edges since its nontrivial components have total at most \(2a\) vertices and maximum degree eight. Its heaviest \(a-1\) elements lie in a hyperplane and have mass at least \((a-1)/(8a)\ge1/16\) for \(a\ge2\). Thus for \(n\ge32\) no flat of rank at least two meets the published \(<1/r\) density condition; no restricted cogirth passes the published large-cogirth threshold either. These are concrete separations from the [Davis half-weight/dense-flat theorem](https://itsdavis.com/solved-conjectures/results/stanley-pure-o-sequence/). No claim is made to exclude every individual internally-perfect or coparking certificate; a focused literature search did not locate the full supersolvable or chordal result.