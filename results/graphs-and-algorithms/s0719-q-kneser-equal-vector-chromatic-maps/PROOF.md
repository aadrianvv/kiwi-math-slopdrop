# All equal-vector-chromatic homomorphisms between non-middle q-Kneser graphs

## 1. Exact scope

For a prime power q, write \(K_q(n,k)\) for the graph of k-dimensional subspaces of \(\mathbb F_q^n\), with adjacency meaning trivial intersection, and let \([a]_q=(q^a-1)/(q-1)\). Assume \(n>2k\ge2\) and \(n'>2k'\ge2\). The vector chromatic number of these graphs is \([n]_q/[k]_q\) (respectively the primed ratio), as in Godsil–Roberson–Rooney–Šámal–Varvitsiotis, [*Graph homomorphisms via vector colorings*, EJC 2019, Appendix A](https://arxiv.org/pdf/1610.10002#page=18). Their [§4.2, following Theorem 4.3](https://www.sciencedirect.com/science/article/pii/S0195669819300411/pdf#page=14) explicitly asks for a necessary and sufficient condition at equal vector chromatic number and whether only the known field-restriction cases occur. This question already appears in their 2016 preprint. The equality hypothesis throughout this note is
\[
 \frac{[n]_q}{[k]_q}=\frac{[n']_{q'}}{[k']_{q'}}.
\tag{1}
\]

**Theorem.**
* If \(k\ge2\), a homomorphism \(K_q(n,k)\to K_{q'}(n',k')\) exists if and only if there is an integer \(r\ge1\) with
\[
 q=(q')^r,\qquad n'=rn,\qquad k'=rk.
\tag{2}
\]
Moreover, every homomorphism is field restriction followed by an invertible \(\mathbb F_{q'}\)-semilinear coordinate map. In particular it is an induced embedding.
* If \(k=1\), (1) already implies \(k'\mid n'\) and there is always a homomorphism. Such homomorphisms are precisely the bijections from the source's \([n]_q\) points onto a \(k'\)-spread of the target vector space. The spread need not be Desarguesian.

Field restriction in (2), proving sufficiency, is the map in Chowdhury–Godsil–Royle, [*Colouring lines in projective space* (2006)](https://doi.org/10.1016/j.jcta.2005.01.010). Theorem 4.3 of the 2019 paper already proves the necessary inclusion of normalized intersection spectra. Its condition at intersection dimensions one and two implies (2) by the elementary valuation below. We give a different proof of rigidity, recovering the actual geometry of every map from a saturated family of point stars, and also treat rank one. A targeted search did not locate this classification in the later literature; the strict-dimension hypotheses are the published §4.2 scope, not a claim to settle homomorphisms of unequal vector chromatic numbers or both middle dimensions.

## 2. Point labels recovered from point-star pullbacks

Let \(X=\mathbb F_q^n\), \(Y=\mathbb F_{q'}^{n'}\), \(\mathcal P(X),\mathcal P(Y)\) their projective point sets, and f a graph homomorphism. For each \(Q\in\mathcal P(Y)\), the family \(\mathcal F_Q=\{U\in\operatorname{Gr}_k(X):Q\subseteq f(U)\}\) is intersecting: otherwise two disjoint source subspaces would have images meeting in Q. By the vector-space Erdős–Ko–Rado theorem (Hsieh [1975](https://doi.org/10.1016/0012-365X(75)90091-6), see the precise equality statement in [Blokhuis et al., Theorem 1.3](https://www.renyi.hu/~pfrankl/2010-1.pdf#page=2), and [Tanaka's equality classification](https://doi.org/10.1016/j.jcta.2005.08.006)), its size is at most \(\binom{n-1}{k-1}_q\), with equality only for a point star when \(n>2k\). Here the subscript q denotes the Gaussian binomial coefficient. Summing over all Q gives exactly \([k']_{q'}\binom nk_q\). Because the proportion of k-subspaces containing a fixed point is \([k]_q/[n]_q\) by flag counting, (1) makes this the sum of the EKR upper bounds. Thus equality holds for every Q.

For \(k\ge2\), let \(\pi(Q)\) be the unique point \(P\in\mathcal P(X)\) whose star equals \(\mathcal F_Q\). For every k-space U, the target points of \(f(U)\) are exactly those Q with \(\pi(Q)\subseteq U\). The fiber sizes \(w_P=|\pi^{-1}(P)|\) are constant: if \(M\) is the point/k-space incidence matrix with rows indexed by U and columns by P, then \(Mw=[k']_{q'}\mathbf 1\) while \(M\mathbf 1=[k]_q\mathbf 1\). The matrix \(M^\mathsf T M\) has constant diagonal a and constant off-diagonal b by transitivity on points and ordered distinct point pairs, with \(a>b\) because a k-space can contain either point but omit the other. Therefore \(M\) has full column rank, giving \(w_P=m=[k']_{q'}/[k]_q>0\) everywhere.

For every source subspace \(A\) with \(\dim A\le k\) put
\[
 E(A)=\bigcap_{U\in\operatorname{Gr}_k(X):\,U\supseteq A}f(U).
\tag{3}
\]
Since the intersection of all k-spaces containing A is exactly A, the projective points of \(E(A)\) are precisely the fibers over the projective points of A. In particular
\[
 [\dim E(A)]_{q'}=m[\dim A]_q .
\tag{4}
\]
The dimension \(\dim E(A)\) depends only on \(\dim A\); put \(r=\dim E(P)\) for any point P and \(s=\dim E(A)\) for a 2-space A. Both are positive, \(s>r\), and (4) gives \(m=[r]_{q'}\) and \([s]_{q'}=(q+1)[r]_{q'}\). Clearing denominators,
\[
 (q')^r\bigl(q+1-(q')^{s-r}\bigr)=q.
\]
The characteristic prime p of \(q'\) divides q, which is itself a prime power; the factor in parentheses is 1 modulo p. The valuation at p therefore gives \(q=(q')^r\); the same identity then gives \(s=2r\). Since \([r]_{q'}[k]_q=[rk]_{q'}\) and by (1) also \([r]_{q'}[n]_q=[rn]_{q'}=[n']_{q'}\), strict monotonicity of q-integers yields \(k'=rk\) and \(n'=rn\). This proves necessity.

## 3. Normality forces field restriction

The r-spaces \(E(P)\), over all source points P, partition the nonzero vectors of Y because their projective-point fibers partition \(\mathcal P(Y)\). For distinct P and R in X, their target spaces are disjoint and span \(E(P+R)\): they lie in it by (3), and both their sum and \(E(P+R)\) have dimension \(2r\). In particular \(E(P)+E(R)\) is partitioned by the spread elements \(E(T)\) for the source points \(T\subseteq P+R\). This is exactly normality, also called geometricity, of the spread.

The normal-spread theorem of [Barlotti–Cofman (1974)](https://doi.org/10.1007/BF02993602) and Segre says that in dimension \(nr\) over \(\mathbb F_{q'}\) with \(n>2\), a normal spread of r-dimensional vector subspaces is Desarguesian: after a projective coordinate change it consists of the \(\mathbb F_{(q')^r}\)-lines, viewed over \(\mathbb F_{q'}\). See also [Lunardon's Theorem 7 and Corollary 3](https://doi.org/10.1007/s00022-022-00643-5). Here \(n>2k\ge4\), so the hypothesis holds (at \(r=1\) the spread statement is immediate). Under those coordinates \(P\mapsto E(P)\) is a bijection of the projective point sets over \(\mathbb F_q\). The preceding span identity shows it carries full lines onto full lines, so by the fundamental theorem of projective geometry it is induced by an invertible \(\mathbb F_q\)-semilinear map. Such a map remains semilinear on restriction to the unique subfield \(\mathbb F_{q'}\). Composing with the coordinate change identifies \(f(U)\) itself, because its projective points are the union of the fibers for the points of U. Conversely every map in the stated form preserves intersections and dimensions after scaling by r, so gives an induced graph embedding.

## 4. Rank one, including an explicit non-field-restriction map

If \(k=1\), the source graph is complete. Its image must be a clique of \([n]_q\) vertices, i.e. that many pairwise disjoint k'-subspaces of Y. Their total number of nonzero vectors is \([n]_q((q')^{k'}-1)=(q')^{n'}-1\) by (1), so they form a spread. The ratio in (1) is integral, equivalently \((q')^{k'}-1\mid(q')^{n'}-1\); reducing the exponent modulo k' gives \(k'\mid n'\). Conversely the standard spread of extension-field lines for \(\mathbb F_{(q')^{k'}}\) exists under this divisibility and has the required cardinality.

One can already see the genuinely broader spread choice in \(K_4(3,1)=K_{21}\to K_2(6,2)\), where both vector chromatic numbers are 21. View \(\mathbb F_4^3\) as a vector space of dimension six over \(\mathbb F_2\). In the Desarguesian spread, replace the three \(\mathbb F_4\)-lines through \(e_1,e_2,e_1+e_2\) by the three planes \(E_\lambda=\operatorname{span}_{\mathbb F_2}(\lambda e_1,\lambda e_2)\) for \(\lambda\in\mathbb F_4^\times\). The replacement partitions exactly the same nine nonzero vectors, so gives a spread. The span \(E_1+\mathbb F_4 e_3\) meets the unchanged spread element \(\mathbb F_4(e_1+e_3)\) in a nonzero vector but does not contain that element (multiply \(e_1+e_3\) by any scalar in \(\mathbb F_4\setminus\mathbb F_2\)). This spread is therefore not normal, hence not Desarguesian. A bijection onto it gives a homomorphism different from field restriction even up to semilinear coordinate changes.
