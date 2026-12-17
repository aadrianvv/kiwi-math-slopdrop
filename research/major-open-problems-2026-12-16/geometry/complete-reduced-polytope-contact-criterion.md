# An exact polytope contact criterion for complete and reduced nonconstant-width examples

17 December 2026. Checkpoint, not a counterexample or a proof of the general conjecture. This reduces the polytope case of Brandenberg–González Merino–Jahn–Martini Open Question 3.1 to a finite face question; no polytope meeting the criterion is presently supplied.

For a full-dimensional polytope \(K\subset\mathbb R^n\), put \(Q=K-K\). Let \(U\) be the finite set of outer normals of its facets (one representative per facet of \(K\)), and put
$$
P_K=\bigcap_{a\in U}\{x:|a\cdot x|\le h_Q(a)\}.
$$
It is a full-dimensional origin-symmetric bounded polytope containing \(Q\). The hyperplanes \(|a\cdot x|=h_Q(a)\) support facets of \(Q\), since \(F_K(a)-F_K(-a)\) contains a translate of the \(K\)-facet at \(a\). Call these the inherited facets. Boundedness follows because the facet normals of a bounded full-dimensional polytope span \(\mathbb R^n\).

**Criterion.** There exists a symmetric norm ball \(B\) for which \(K\) is complete and reduced but not of constant width if and only if the following condition holds: for every vertex \(v\) of \(K\) there are a nonzero \(u_v\) uniquely exposing \(v\) in \(K\) and a point \(y_v\in F_K(-u_v)\) such that
$$
v-y_v\in\operatorname{int}P_K.                                                \tag{1}
$$
In particular an example with a nonpolyhedral norm ball has an example with a polyhedral norm ball for the same \(K\).

### Completeness is governed by inherited widths

Normalize a candidate ball \(B\) so the diameter of \(K\) is one; then \(Q\subset B\). The width of \(K\) is \(r=\max\{s:sB\subset Q\}=\min_{u\ne0}h_Q(u)/h_B(u)\). Completeness for diameter one is equivalent to
$$K=\bigcap_{x\in K}(x+B).$$
Indeed, any point in the intersection can be added to \(K\) while respecting the diameter constraint, and conversely; taking the convex hull preserves the constraint.

If \(K\) is complete, choose \(z\) in the relative interior of a \(K\)-facet at normal \(a\). There is \(x\in K\) with \(z\in\partial(x+B)\); otherwise \(z\) would have positive distance from the complement of every translate \(x+B\), uniformly in compact \(x\in K\), and would be interior to their intersection. Any supporting normal of \(x+B\) at \(z\) is a supporting normal of \(K\) there, hence a positive multiple of \(a\). This yields \(h_K(a)=a\cdot x+h_B(a)\ge-h_K(-a)+h_B(a)\). Since also \(Q\subset B\), \(h_Q(a)=h_B(a)\) for every \(a\in U\). By symmetry this is \(B\subset P_K\).

Conversely suppose \(Q\subset B\subset P_K\). The equalities \(h_B(a)=h_Q(a)\) for \(a\in U\) show the diameter is exactly one. If \(z\) belongs to every translate \(x+B\), choose \(x\) minimizing \(a\cdot x\) in \(K\). Then \(a\cdot z\le-h_K(-a)+h_B(a)=h_K(a)\). The inequalities for all \(a\in U\) say \(z\in K\), so \(K\) is complete.

### Reduced polytopes and uniquely exposed width directions

[M. Lassak, *Characterizations of reduced polytopes in finite-dimensional normed spaces*, Beitr. Algebra Geom. 47 (2006), 559–566](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.47/no.2/18.html) proved the following exact fact, recalled with an alternative short support-fan proof: for an arbitrary symmetric ball \(B\), a polytope \(K\) is reduced if and only if each vertex is uniquely exposed at one side of a minimal-width direction (orient each such direction so that it is the positive side). The sufficient direction is immediate: a proper compact convex subset misses a vertex; in its uniquely exposing direction, its support strictly decreases, while the opposite support cannot increase.

For necessity, choose a vertex \(v\) and let \(K^-=\operatorname{conv}(\operatorname{vert}K\setminus\{v\})\), \(Q^-=K^--K^-\). Suppose there is no direction of minimal \(B\)-width with \(v\) unique on either side. Put \(K_\delta=(1-\delta)K+\delta K^-\), for \(0<\delta<1\). This is proper by evaluating any direction that uniquely exposes \(v\). Its difference body is
$$Q_\delta=(1-\delta)Q+\delta Q^-.$$
Use finitely many extreme rays of a common polyhedral refinement of the domains of linearity of \(h_Q,h_{Q^-}\); these cones can be taken pointed since the normal fan of \(Q\) is pointed. On a ray \(u\) with \(h_{rB}(u)=h_Q(u)\), neither support side drops on removal of \(v\), by hypothesis, so \(h_{Q_\delta}(u)=h_Q(u)\) for all \(\delta\). On every other ray \(h_{rB}(u)<h_Q(u)\), so its inequality persists for all sufficiently small \(\delta>0\). By finiteness choose one common \(\delta>0\). The inequalities extend everywhere by sublinearity of \(h_{rB}\) and linearity of \(h_{Q_\delta}\) on each cone, even if \(Q^-\) is lower-dimensional. Thus \(rB\subset Q_\delta\), so \(K_\delta\) has the same width \(r\) as \(K\), contradicting reducedness. This argument makes no polygonality assumption on \(B\).

### Proof of the criterion

For necessity let \(K\) be a counterexample in its norm and normalize \(B\) as above. Completeness gives \(B\subset P_K\). Since its width is \(r<1\), \(rB\subset\operatorname{int}P_K\). For each vertex choose \(u_v\) by the reducedness characterization. The supporting face of \(rB\) in this direction is nonempty and lies in \(F_Q(u_v)=\{v\}-F_K(-u_v)\). Any of its points is \(v-y_v\) and satisfies (1).

For sufficiency fix \(d_v=v-y_v\) as in (1). Choose \(0<r<1\) such that \(r^{-1}d_v\in P_K\) simultaneously for all vertices. Such an \(r\) exists by finitely many strict inequalities. Define
$$
B=\operatorname{conv}\left(Q\cup\{\pm r^{-1}d_v:v\in\operatorname{vert}K\}\right).
$$
Then \(Q\subset B\subset P_K\), so \(K\) is complete of diameter one. The containment \(rB\subset Q\) holds because \(rQ\subset Q\) and \(d_v\in Q\). Since \(d_v\in F_Q(u_v)\cap rB\), \(h_{rB}(u_v)=h_Q(u_v)\) at every chosen direction. The width is therefore exactly \(r<1\), and the uniquely exposing directions prove reducedness.

### Sources and unresolved part

[Brandenberg, González Merino, Jahn and Martini, Adv. Geom. 19 (2019), Open Question 3.1](https://arxiv.org/pdf/1602.07531#page=3) asks whether completeness and reducedness imply constant width for any convex gauge. Their diameter and directional width are unchanged by replacing a nonsymmetric gauge by half its difference body (p. 3), so the existence question can be phrased using symmetric norm balls as here. Their Lemma 3.2(viii) is the spherical intersection characterization used above. Their Propositions 3.13–3.14 and Remarks 3.15–3.16 give related necessary touching conditions for polytopal norm balls; the present converse characterizes the existence of a suitable norm ball from \(K\) alone, and makes no initial assumption on the candidate norm ball. The known positive scopes include any simplex (Theorem 3.8) and any \(K\) with a smooth extreme point (Theorem 3.18); planar norm completeness already gives constant width. No general solution, counterexample or priority claim is made by this checkpoint.


## Consequence: all pyramids and all polytopes with at most \(n+2\) vertices

**Theorem.** Let \(K\) be a full-dimensional \(n\)-polytope. If \(K\) is a pyramid or has at most \(n+2\) vertices, then completeness and reducedness with respect to any gauge imply constant width.

For a pyramid, take the apex \(v\). Whenever a direction uniquely exposes \(v\), its opposite support face is contained in the base facet. The difference of \(v\) with every point of that face therefore attains the full distance of the two supporting hyperplanes parallel to the base. This lies on an inherited facet of \(Q\), so (1) fails at \(v\). This also gives the simplex case of the theorem, already known.

Suppose \(K\) has exactly \(n+2\) vertices \(x_i\). There is a unique affine dependence up to scale \(\sum_i\lambda_i x_i=0\), \(\sum_i\lambda_i=0\). If \(\lambda_i=0\), the remaining \(n+1\) points are affinely dependent and span a hyperplane (their affine span must have dimension at least \(n-1\) because adding \(x_i\) yields dimension \(n\)). Thus \(K\) is a pyramid with apex \(x_i\). We may assume then that all \(\lambda_i\ne0\). Write \(v=x_i\) for an index with smallest \(|\lambda_i|\) globally.

For every index \(j\) of opposite sign to \(i\), the remaining \(n\) vertices form a facet \(F_{ij}\) of \(K\). To verify both this and the exact opposite support, consider the linear evaluation map taking an affine function to its \(n+2\) values on the vertices. Its image is the codimension-one subspace \(\sum_k\lambda_k t_k=0\), by full dimensionality and the affine dependence. Thus the values
$$ t_i=|\lambda_j|,\qquad t_j=|\lambda_i|,\qquad t_k=0\ (k\notin\{i,j\}) $$
are those of an affine function \(\ell\). The \(n\) other vertices are affinely independent, since the sole affine dependence has full support; accordingly \(\ell=0\) supports a facet \(F_{ij}\). On the opposite support \(\ell=|\lambda_j|\), the vertex \(v\) is present, possibly tied with \(x_j\) when the absolute coefficients coincide. For every \(y\in F_{ij}\) the difference \(v-y\) therefore saturates the inherited strip from this facet.

If \(v\) had the witness required in (1), its opposite exposed face \(Y=F_K(-u_v)\) would be a proper face not containing \(v\). For each index \(j\) of sign opposite to \(i\), it would not be contained in \(F_{ij}\), since the chosen difference avoids that inherited facet. The only vertex besides \(v\) absent from \(F_{ij}\) is \(x_j\), so \(Y\) would contain **all** vertices of the opposite sign. The affine dependence with all coefficients nonzero gives a point in both convex hulls of the sign groups, by normalizing the two positive sums. A supporting functional maximizing at the whole opposite-sign group also maximizes at this common point. The positive coefficients on all vertices of the sign group of \(i\) force it to maximize on those vertices as well. Thus \(Y=K\), a contradiction. So \(v\) fails (1), proving the theorem.

A targeted search combining complete/reduced and constant-width with \(n+2\) vertices, five-vertex 3-polytopes, and pyramids found the original simplex and smooth-extreme-point results, and that paper's mention of a double-pyramid in its **different** problem of perfect norm-ball structure (§4), not this consequence for the outer polytope \(K\). This is a scoped positive result; the general complete/reduced question is still open here.
