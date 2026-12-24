# New irreducible differential lattices from flags of nilpotent modules

**Theorem.** For every finite field \(\mathbb F_q\) and integer \(m\ge2\), there is a directly indecomposable \(r\)-differential lattice, \(r=[m]_q=(q^m-1)/(q-1)\), isomorphic to neither Young's lattice \(Y\) nor the Young–Fibonacci lattice \(Z(r)\). In particular there is one for \(r=3\). For every integer \(r\ge3\), there is an \(r\)-differential lattice which is not a product of any copies of \(Y\) and \(Z(j)\).

The literal existence question is the last sentence of [Stanley, *Differential posets* (1988), §6, Problem 2, printed p. 958](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf#page=40): whether irreducible differential lattices other than \(Y,Z(r)\) exist. The product prediction is recorded in [Qing (2008), p. 51](https://web.math.utk.edu/~yqing/MasterThesis.pdf#page=51) and [Stanley's MIT 18.318 (2006), Problem Set 5, question 1](https://ocw.mit.edu/courses/18-318-topics-in-algebraic-combinatorics-spring-2006/46726cc83fd077ef17ffcf60f46b695e_hw5.pdf#page=1). This does not classify the new irreducibles, and does not settle the \(r=2\) case.

## 1. The lattice and its covers

Work over \(k=\mathbb F_q\). Let \(M\) have basis \(e_{a,j}\) for \(1\le a\le m,\ j\ge1\), with linear map \(T e_{a,1}=0,\ T e_{a,j}=e_{a,j-1}\) for \(j>1\). Thus \(T\) is surjective, locally nilpotent, and \(\dim\ker T=m\). Equivalently, \(M=(k[t,t^{-1}]/k[t])^m\) with \(T\) multiplication by \(t\), the direct sum of \(m\) \(t\)-Prüfer modules.

Let \(P=P(q,m)\) be the coordinatewise inclusion lattice of flags
\[
  U=(U_0\supseteq U_1\supseteq\cdots),
\]
of finite-dimensional \(T\)-stable subspaces of \(M\), with only finitely many nonzero terms. Sum and intersection are taken coordinatewise and preserve these conditions, giving join and meet. The zero flag is the unique bottom. Put \(\rho(U)=\sum_{i\ge0}\dim U_i\). If \(U<V\), take the first index \(i\) at which they differ. The action on \(V_i/U_i\) is nonzero-dimensional and nilpotent, so there is an invariant line in its kernel. Enlarging \(U_i\) along this line is allowed: the preceding component (if any) equals \(V_{i-1}\) and contains \(V_i\), and the following component was already contained in \(U_i\). This gives a rank-one increase between \(U\) and \(V\). It follows that \(\rho\) is the ranked-lattice rank, each cover changes exactly one component by dimension one, and every such allowed change is a cover. Each rank \(n\) is finite: the first \(n\) coordinates suffice, and \(U_0\subseteq\ker T^n\) because its finite nilpotent restriction has dimension at most \(n\).

The usual dimension equation, summed over coordinates, gives
\[
 \rho(X\vee Y)+\rho(X\wedge Y)=\rho(X)+\rho(Y).
\]
For distinct elements of the same rank \(n\), any common lower cover has to be their meet, and then the join has rank \(n+1\) and is their unique common upper cover. Conversely a common upper cover has to be their join, and the meet has rank \(n-1\). Distinct ranks have no common covers in either direction. This proves Stanley's off-diagonal differential axiom independently of the degree computation below.

## 2. The up–down cancellation

For a fixed \(U\), put \(W_i=U_i/U_{i+1}\) for \(i\ge0\), and let \(T_i\) be the induced nilpotent map on \(W_i\).

* A downward cover obtained by changing \(U_i\) is precisely an invariant hyperplane in \(W_i\). Since the induced map on its one-dimensional quotient must be zero, the hyperplane contains \(T_i W_i\). The number is \([\dim\operatorname{coker}T_i]_q\), where \([d]_q=(q^d-1)/(q-1)\).
* An upward cover obtained by changing \(U_{i+1}\) is precisely a line of \(W_i\) killed by \(T_i\). The number is \([\dim\ker T_i]_q\).

The two numbers agree by rank–nullity on the finite-dimensional \(W_i\). Summing over \(i\), every downward contribution is canceled by the upward contribution one coordinate later. The only remaining upward contribution is at \(U_0\): it is the number of lines in \(T^{-1}U_0/U_0\). Surjectivity \(T:T^{-1}U_0\to U_0\) gives \(\dim(T^{-1}U_0)=\dim U_0+m\), so this contributes exactly \([m]_q\), independent of \(U\). Thus \(P\) is \(r\)-differential in the ordinary unweighted sense: on the free span of its elements the unweighted cover operators satisfy \(DU-UD=rI\).

## 3. Indecomposability and the classical exclusions

The atoms are the flags \((L,0,\ldots)\) for lines \(L\subseteq\ker T\). Any two distinct atoms have join \((L+L',0,\ldots)\), with \(q+1\ge3\) atoms below it. In a product of two nontrivial ranked lattices with bottom, take atoms in different factors; their join has exactly two atoms below it. Each factor in a nontrivial poset product decomposition of \(P\) has a bottom and an atom, by looking at its slice with the other coordinate at the bottom, whose principal ideals are finite. Thus \(P\) is directly indecomposable even as an order product. It is not \(Y\), which has only one atom.

Fix a line \(L\subseteq\ker T\). The interval
\[
   [(L,0,0,\ldots),(T^{-1}L,L,0,\ldots)]
\]
is the product of \(\operatorname{Sub}_k(T^{-1}L/L)\) with the two-element chain. Indeed the first component varies freely between \(L\) and \(T^{-1}L\), the second between \(0\) and \(L\), and the two choices are automatically nested; the first quotient is \(m\)-dimensional and killed by \(T\). This is a complemented interval of length \(m+1\ge3\). In contrast [Stanley, Proposition 5.4, printed p. 953](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf#page=35) establishes that every complemented interval in \(Z(r)\) has length at most two. Thus \(P\not\cong Z(r)\).

For the last assertion of the theorem, take \(P(2,2)\times Y^{r-3}\). Degrees add under direct product (the two cover operators in different coordinates commute), so this is \(r\)-differential. On the atoms of any lattice with bottom, draw an edge when the join of the two atoms has at least three atoms below it. In our product, the three \(P(2,2)\) atoms form the only nonsingleton component. In a product of \(Y\)'s and \(Z(j)\)'s, different factors never create such edges. For \(j\ge3\) the \(j\) atoms of \(Z(j)\) form one clique, since the rank-two letter \(2\) covers all of them; the other factors give only isolated atom-vertices. Hence a product isomorphism would identify the distinguished atom-triple with the full atom set of a \(Z(3)\) factor. The sublattice of elements having no atom below them outside that triple is exactly the corresponding factor slice: every nonzero element in any other factor has an atom below it. This sublattice is \(P(2,2)\) in our product, not \(Z(3)\), a contradiction.

## 4. Prior scope

Stanley's Propositions 5.4–5.5 classify respectively the case of complemented intervals of length at most two and the distributive case; neither contains the present family. [Byrnes, *Structural Aspects of Differential Posets*, Ch. 6](https://www-users.cse.umn.edu/~reiner/ByrnesThesis.pdf#page=53) proves the \(r=1\) classification (and repairs the argument in Qing's thesis). Wagner reflection makes many differential *posets* and is a different mechanism: a generic reflection extension of a partial lattice need not be a lattice. The 2026 answers by Dai et al. to [Stanley's weighted multichain problem](https://arxiv.org/abs/2607.24541) and [rankwise lower-bound problem](https://arxiv.org/abs/2607.22988) address different questions, not this existence of irreducible lattices. The [Worley classification](https://arxiv.org/abs/2511.07611v2) imposes extra weighted-distributive hypotheses and explicitly separates the nondistributive \(Z(j)\)'s; the lattice here contains a subspace diamond. Targeted searches for finite-field invariant-flag, Prüfer-module and nonclassical differential-lattice constructions located no earlier instance of this \(r\)-differential lattice or another solution to the literal irreducible-existence question.
