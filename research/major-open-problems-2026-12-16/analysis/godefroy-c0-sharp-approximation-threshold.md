# The sharp constant for bounded versus metric approximation in subspaces of \(c_0\)

**Theorem.** (i) If an \(M\)-embedded Banach space has the \(\lambda\)-bounded approximation property for some \(\lambda<2\), it and its dual have the metric approximation property. The approximating finite-rank maps need not commute, and no separability is needed for this implication. (ii) There is a closed subspace of \(c_0\) with a finite-dimensional decomposition whose partial-sum projections have norm at most \(2\), but whose dual fails even the approximation property. Its Banach–Mazur distance from the class of spaces with the metric approximation property is exactly \(2\), attained by an explicit equivalent norm with a monotone finite-dimensional decomposition.

**Source and prior.** Godefroy, [*The Banach Space \(c_0\)* (2001), Theorem VI.1 and Corollary VI.2, pp. 18–20](https://matematicas.unex.es/~extracta/Vol-16-1/16j1gode.pdf#page=18), gives the implication below \(2\) **assuming commuting** finite-rank approximations, and infers the Banach–Mazur implication below \(2\). His [§VII, §VI, pp. 22–23](https://matematicas.unex.es/~extracta/Vol-16-1/16j1gode.pdf#page=22) asks whether commutativity can be dropped for subspaces of \(c_0\) and proposes \(2\) as the sharp threshold, against his bound \(8\) for a Johnson–Schechtman example. [Zolk, JMAA 358 (2009), Theorem 1](https://doi.org/10.1016/j.jmaa.2009.05.013) improved the upper bound from \(8\) to \(6\); his [2010 thesis, Chapter 5, Corollary 5.10 and its sequel](https://dspace.ut.ee/server/api/core/bitstreams/917e5084-80b1-4f25-b4f9-f0d38c156fde/content#page=70) explicitly leaves the optimal Banach–Mazur threshold open. The old Johnson–Schechtman sequence construction and the dual-complement obstruction are not new. The upper example below uses a particular isometric embedding into \(c_0\), not a claim about every norm or embedding of the Johnson–Schechtman space. The endpoint claim is for finite-dimensional decompositions, not a claimed Schauder-basis constant.

## 1. Gap \(<2\) without commutativity

Recall that AP approximates the identity uniformly on compact sets by finite-rank operators; \(\lambda\)-BAP requires these operators bounded in norm by \(\lambda\); MAP is \(1\)-BAP. An \(M\)-embedded space \(X\) has the canonical decomposition
\[
X^{***}=X^*\oplus_1 X^\perp,
\]
with \(X^\perp\) the annihilator of \(X\) in \(X^{***}\). Thus the norm of an extension \(u+h\) of \(u\in X^*\), \(h\in X^\perp\), equals \(\|u\|+\|h\|\). This applies to every closed subspace of \(c_0\), by [Harmand–Werner–Werner, Chapter III, Proposition 1.2, Example 1.4(a), and Theorem 1.6](https://page.mi.fu-berlin.de/werner99/mbuch/buch3.pdf).

Suppose \((R_i)\) is a net of finite-rank operators on \(X\), \(\|R_i\|\le\lambda<2\), converging strongly to the identity. For \(u_1,\ldots,u_m\in X^*\), with \(R=\max_j\|u_j\|\), consider the tuples \(\mathbf u_i=(R_i^*u_1,\ldots,R_i^*u_m)\) as elements of \((X^{***})^m\). Banach–Alaoglu gives a simultaneous weak-star subnet limit \(\mathbf v\) in a product of balls. Its \(j\)-th coordinate restricts to \(u_j\) on \(X\) by the strong convergence on \(X\). Since \(\|v_j\|\le\lambda\|u_j\|\), the \(\ell^1\) identity gives
\[
\max_j\|v_j-u_j\|\le(\lambda-1)R. \tag{1}
\]

It follows that \(\mathbf u=(u_j)_j\) is at distance at most \((\lambda-1)R\) from the convex hull of \(\{\mathbf u_i\}\) in \((X^*)^m\) with its maximum norm. Otherwise, real Hahn–Banach separation, applied to this convex hull and an open ball about \(\mathbf u\) of radius strictly between \((\lambda-1)R\) and their distance, would give a norm-one functional with a strict separation bound larger than \((\lambda-1)R\) on all the tuples. Such a functional is the real part of evaluation against a tuple in \((X^{**})^m\) with sum norm one; in the real case omit the real part. It has the same norm on \((X^{***})^m\) through this pairing and is continuous there in the product weak-star topology. Its bound would persist at \(\mathbf v\), contradicting (1).

Fix \(\lambda-1<a<b<1\). For any nonempty norm-compact \(K\subset X^*\) of positive radius \(r=\sup_{u\in K}\|u\|\), choose a finite net of \(K\) with points in \(K\) and mesh at most \((b-a)r/(1+\lambda)\). The preceding tuple conclusion supplies one finite convex combination \(Q\) of the adjoints \(R_i^*\) with error at most \(ar\) at every net point. Since \(\|I-Q\|\le1+\lambda\), this yields
\[
\sup_{u\in K}\|(I-Q)u\|\le b r. \tag{2}
\]
For \(r=0\) there is nothing to approximate. Starting from \(K_0=K\), apply (2) to each compact \(K_{j-1}\) to get \(Q_j\), and set \(K_j=(I-Q_j)K_{j-1}\). The operator
\[
A_N=I-(I-Q_N)\cdots(I-Q_1)
\]
is finite rank: \(A_0=0\) and \(A_N=A_{N-1}+Q_N(I-A_{N-1})\). Its approximation error on \(K\) is at most \(b^N r\). Thus \(X^*\) has AP. The norms of \(A_N\) need not be uniformly bounded; AP is exactly the intermediate conclusion needed here.

The dual of an \(M\)-embedded space has the Radon–Nikodým property, by [Harmand–Werner–Werner, Theorem III.3.1, p. 126](https://page.mi.fu-berlin.de/werner99/mbuch/buch3.pdf#page=26). The classical Grothendieck implication AP \(\Rightarrow\) MAP for a dual with the Radon–Nikodým property applies to \(X^*\) (see [Oja, *The impact of the Radon–Nikodým property on the weak bounded approximation property*, 2006, abstract and final section](https://www.rac.es/ficheros/doc/00229.pdf)). MAP of \(X^*\) descends to \(X\), the usual principle of local reflexivity consequence [Lindenstrauss–Tzafriri, *Classical Banach Spaces I*, Theorem 1.e.7](https://link.springer.com/book/10.1007/978-3-662-53294-2), also used in Godefroy's proof of VI.1 (loc. cit.). In the separable original setting one can instead use Grothendieck's separable-dual theorem, Lindenstrauss–Tzafriri Theorem 1.e.15, as Godefroy does. This proves (i). In particular, for separable \(X\) one may afterwards recover commuting metric approximations by the classical Casazza–Kalton theorem, but commutativity is not used in the argument.

## 2. An isometric \(c_0\) endpoint: commuting projections of norm \(2\), no MAP

Take a closed subspace \(Y\subset c_0\) without AP and an increasing sequence of finite-dimensional subspaces \(Y_n\) with dense union in \(Y\). Such \(Y\) is the classical Enflo example cited by Godefroy for Theorem VI.3; equivalently see [Lindenstrauss–Tzafriri, *Classical Banach Spaces I*, Theorem 2.d.6](https://link.springer.com/book/10.1007/978-3-662-53294-2). Use the underlying Johnson–Schechtman vector space of sequences \(x=(y_n)\), \(y_n\in Y_n\), with \(y_n\to y\) in norm, but give it the norm
\[
\|x\|_X=\max\{\|y\|,\ \sup_n\|y_n-y\|\}. \tag{3}
\]
It is equivalent to \(\sup_n\|y_n\|\) (each comparison costs at most \(2\)), under which the space is closed in the Banach space of convergent \(Y\)-valued sequences. Moreover \((y_n)\mapsto(y,(y_n-y)_{n\ge1})\) is an isometry into a countable-coordinate \(c_0\): in the array of differences only finitely many rows have norm exceeding any given positive threshold, and each row is itself a \(c_0\) sequence. Flatten the countably many coordinates to get a closed subspace of the scalar \(c_0\).

For \(m\ge1\), define \(P_m(y_n)=(y_1,\ldots,y_m,y_m,y_m,\ldots)\). Nesting \(Y_m\subset Y_n\) for \(n\ge m\) makes this legitimate. The maps have finite rank, are projections, satisfy \(P_mP_n=P_nP_m=P_{\min(m,n)}\), and tend strongly to the identity because \(y_n\to y\). Their finite-dimensional ranges and the differences \(P_m-P_{m-1}\) give a finite-dimensional decomposition (zero increments can be omitted). From the new limit \(y_m\) and the new differences \(y_i-y_m\) for \(i\le m\), the triangle inequality in (3) gives \(\|P_m\|\le2\). In fact equality holds whenever \(Y_m\ne0\), by taking a nonzero \(v\in Y_m\), \(y_m=2v\), \(y_n=0\) for \(n<m\), and \(y_n=v\) for \(n>m\).

For completeness, the dual obstruction of Godefroy's Fact VI.4 persists directly under (3). The limit map \(L:X\to Y\) is surjective by density of the \(Y_n\), and contractive. For \(v\in Y_n\), let \(j_n(v)\in X\) be zero before \(n\) and identically \(v\) from \(n\) onward. It has norm \(\|v\|\) and \(L j_n(v)=v\). Fix a free ultrafilter on the positive integers. For \(f\in X^*\) and \(v\) in the union of the \(Y_n\), put \(B(f)(v)=\lim_{\mathcal U} f(j_n(v))\), ignoring the finite set of indices before \(j_n(v)\) is defined. The definition is linear in both variables since every finite tuple of such \(v\)'s is in \(Y_n\) for all sufficiently large \(n\). The bound \(|B(f)(v)|\le\|f\|\|v\|\) extends it to \(Y\), and \(B L^*=I_{Y^*}\). Thus \(Y^*\) is complemented in \(X^*\). Since AP descends from a dual to its predual (again Theorem 1.e.7), \(Y^*\) has no AP, and hence neither does \(X^*\). If \(X\) had MAP, part (i) would give MAP for \(X^*\), impossible. This proves the sharpness of \(2\) even with commuting finite-rank projections; no general BAP-to-MAP claim outside the \(M\)-embedded setting is made.

## 3. Exact, attained Banach–Mazur distance

On the same underlying sequence space give the comparison norm
\[
\|x\|_{\mathrm{diam}}=\operatorname{diam}\{0,y_1,y_2,\ldots\},
\]
using the norm metric of \(Y\). The projections \(P_m\) are contractions for this norm because after projection the set whose diameter is measured is a subset of the original set. They still converge strongly, so this renormed space \(W\) has MAP. Taking \(y\) as a limit of the \(y_n\)'s gives \(\|x\|_X\le\|x\|_{\mathrm{diam}}\). The triangle inequality, using the common center \(y\) also for \(0\), gives \(\|x\|_{\mathrm{diam}}\le2\|x\|_X\). Hence \(d_{\mathrm{BM}}(X,W)\le2\).

If \(Z\) had MAP and \(d_{\mathrm{BM}}(X,Z)<2\), pulling its finite-rank contractions back through an isomorphism of distortion less than \(2\) would give \(X\) the \(\lambda\)-BAP for some \(\lambda<2\), contrary to (i) and §2. Therefore the distance to every MAP space is at least \(2\), and the explicit \(W\) attains that exact value. This settles the sharpness question without needing the older general extension estimate for embeddings of convergent-sequence spaces into \(c_0\).
