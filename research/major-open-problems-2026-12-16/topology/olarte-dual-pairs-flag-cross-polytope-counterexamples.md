# The cross-polytope dual-pair conjecture is false, even for flag spheres

Olarte, Santos, Spreer and Stump ask whether every dual pair in a \(d\)-dimensional flag simplicial complex without boundary has the same minimal-generator pattern as some dual pair in the boundary of the \((d+1)\)-dimensional cross-polytope. This is Conjecture 3.5 of the [published JCTA article (2020), §3.2](https://doi.org/10.1016/j.jcta.2019.105205), and Conjecture 3.8 of the [author preprint, arXiv:1710.02518, p. 14](https://arxiv.org/pdf/1710.02518#page=14), first posted in 2017. It is an auxiliary structural conjecture. It is not the article’s main conjecture about intersecting families of facets.

**Theorem.** For every \(d\ge2\), there is a pure flag \(d\)-complex without boundary carrying a dual pair with \(2d+2^d\) essential vertices. For every \(d\ge3\), the ambient complex can be a flag simplicial \(d\)-sphere, with \(2(d-1)+2^d\) essential vertices. Both numbers exceed the \(2(d+1)\) vertices of the comparison cross-polytope. In particular, the conjecture already fails in dimension two, immediately above the proven dimension-one case. The smallest spherical example claimed here has dimension three.

## 1. Dual closure and singleton witnesses

For a family \(\mathcal A\) of faces of a fixed complex \(D\), let \(\mathcal A^*\) consist of all faces of \(D\) meeting every face of \(\mathcal A\). This is the authors’ duality (the face cut includes all faces, not just facets). A dual pair is a pair of families each the other’s dual. Essential vertices are those appearing in an inclusion-minimal face of either side. The article’s isomorphism, up to swapping the two sides, is a bijection on essential vertices carrying the minimal generators to the minimal generators. In particular essential-vertex cardinality is an invariant.

Suppose two families \(\mathcal A,\mathcal B\) of faces cross-intersect. Then \(\mathcal B\subseteq\mathcal A^*\), \(\mathcal A\subseteq\mathcal A^{**}\), and \((\mathcal A^{**},\mathcal A^*)\) is a dual pair since \(\mathcal A^{***}=\mathcal A^*\). To see the last identity, \(\mathcal A\subseteq\mathcal A^{**}\) gives \(\mathcal A^{***}\subseteq\mathcal A^*\), and the other inclusion is the double-dual containment applied to \(\mathcal A^*\).

If for each \(v\in A\in\mathcal A\) there is a \(B\in\mathcal B\) with \(A\cap B=\{v\}\), then \(A\) is minimal in \(\mathcal A^{**}\): any proper subset misses at least one of those witnesses. Likewise if every \(v\in B\in\mathcal B\) has a singleton intersection witness from \(\mathcal A\), then \(B\) is minimal in \(\mathcal A^*\). Thus we need not compute any other minimal generators.

## 2. Counterexamples in all dimensions \(d\ge2\)

Fix \(m\ge2\). Use the clique complex of the complete \((m+1)\)-partite graph with \(m\) two-element parts \(\{c_{i,0},c_{i,1}\}\), \(1\le i\le m\), and a last part of \(2^m\) vertices \(\ell_\alpha\), indexed by binary words \(\alpha\in\{0,1\}^m\). It is flag and pure of dimension \(m\). A ridge leaves one part unused, with at least two choices, so every nonmaximal face is in at least two facets.

Let \(C_\alpha=\{c_{i,\alpha_i}:1\le i\le m\}\) and let \(\bar\alpha\) be the coordinatewise complement of \(\alpha\). Use
\[
 A_\alpha=C_\alpha\cup\{\ell_\alpha\},\qquad
 B_\alpha=C_{\bar\alpha}\cup\{\ell_\alpha\}.
\]
These are faces. Equal indices give intersection exactly \(\ell_\alpha\). For distinct \(\alpha,\beta\), \(A_\alpha\cap B_\beta\) contains one center for every coordinate in which the indices differ, and no leaf. In particular these families cross-intersect. Flipping just the marked coordinate of the opposite index supplies the singleton witness for each center in either family. Section 1 therefore makes every displayed generator minimal in its respective side of the dual pair. Every vertex appears in one of them, giving \(2m+2^m\) essential vertices. This contradicts the cross-polytope assertion for \(d=m\).

## 3. Counterexamples on spheres in all dimensions \(d\ge3\)

Keep \(m\ge2\) and the same center parts, now joined with the cycle \(C_{2^{m+1}}\) in place of the discrete last part. The centers are the join of \(m\) zero-spheres, hence a simplicial \((m-1)\)-sphere, and the cycle is a simplicial \(1\)-sphere. Their join is a simplicial \((m+1)\)-sphere. Both factors are flag (the cycle length is at least eight), so the join is flag. Label the disjoint matching edges of the cycle \(E_\alpha=\{2j,2j+1\}\), where \(j\in\{0,\ldots,2^m-1\}\) is the integer represented by \(\alpha\).

For every \(\alpha\), put the two faces \(A_{\alpha,x}=C_\alpha\cup\{x\}\), \(x\in E_\alpha\), in \(\mathcal A\), and put the face \(B_\alpha=C_{\bar\alpha}\cup E_\alpha\) in \(\mathcal B\). The \(A\)'s are faces by the join rule, and the \(B\)'s are facets because both endpoints of \(E_\alpha\) are adjacent in the cycle. The intersection of \(A_{\alpha,x}\) with \(B_\alpha\) is exactly \(\{x\}\), giving the required leaf witness on each side, separately for both endpoints in \(B_\alpha\). For \(\alpha\ne\beta\), the two leaf sets are disjoint and the intersection of \(A_{\alpha,x}\) with \(B_\beta\) has a center for each differing bit. In particular the families cross-intersect, and differing in one bit gives the respective singleton center witness on either side (choose either endpoint for the \(A\)-witness to a center in \(B\)). Section 1 again makes all the displayed faces minimal in the appropriate sides. Thus there are \(2m+2^{m+1}\) essential vertices. Here \(d=m+1\), so this exceeds \(2(d+1)\) already at \(m=2\).

## 4. Scope and priority

The dimension-one classification being contradicted only as a *generalization* is Proposition 3.7 of the arXiv preprint (§3.2; Proposition 3.4 in the published numbering). The main pure-EKR conjecture is not affected by our construction. In fact, the ambient complexes in §2 are complete multipartite clique complexes and so are known to satisfy pure-EKR by Holroyd–Spencer–Talbot, as credited in the original article. This highlights the distinction: matching the facet EKR bound does not force a cross-polytope classification of all the dual-pair generators.

A focused search by author names, the exact adjacent wording and both conjecture numbers found no previously published counterexample. Direct code searches of Kiwi and Cinna’s solved-conjectures repository likewise found no matching entry. Recent work about polygon triangulations or Chvátal’s down-set conjecture is about different questions and is not used here.