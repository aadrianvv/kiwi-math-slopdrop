# Levinger concavity: exact support and forest-bias classifications

Research draft, 19 December 2026. For a finite entrywise nonnegative real matrix \(A\), put \(L_A(t)=\rho((1-t)A+tA^{\mathsf T})\) for \(0\le t\le1\). This is the Perron root, continuous and symmetric about \(1/2\). Altenberg–Cohen's [published article](https://lab.rockefeller.edu/cohenje/assets/file/444AltenbergCohenNonconcavityLevingersFunctionLinAlgApplic2020.pdf#page=1), LAA **606** (2020), 201–218, abstract and final paragraph of §5, asks for a characterization of the classes or parameter ranges guaranteeing concavity. They disprove the unrestricted assertion, prove all \(2\times2\) matrices and several structured families (including the hollow one-way path), and already use a maximum of two crossing block profiles, preserved under a small perturbation. We use that negative mechanism with credit. The results here classify two precise support classes; they do not characterize individual matrices without these quantifiers. Searches for the hollow triangle, star/forest, and exact support/bias classification, including on the discovery branch, did not locate the following results.

**Theorem 1 (arbitrary directional weights).** Fix a simple graph \(G\) and a set \(D\) of allowed diagonal positions. Each unordered edge \(\{i,j\}\) of \(G\) must have \(A_{ij}+A_{ji}>0\), with both directions otherwise unrestricted; all other off-diagonal entries are zero. Only the diagonal positions in \(D\) may be positive. The function \(L_A\) is concave for **every** such matrix if and only if there are no two vertex-disjoint support items of which at least one is an ordinary edge. The support items are the ordinary edges of \(G\) and the singleton vertices of \(D\); two singletons alone are harmless. Thus for hollow matrices the exact condition is matching number at most one. A component containing edges must then be a star or triangle and be the only nontrivial component. In particular every hollow \(3\times3\) matrix has a concave Levinger function, although the diagonal-bearing \(3\times3\) case is false in the original paper.

**Theorem 2 (fixed bias, forests).** Fix a hollow forest \(G\) and numbers \(\beta_e\in[0,1]\) on its edges. Require \(|A_{ij}-A_{ji}|/(A_{ij}+A_{ji})=\beta_e\) at each edge, and allow every choice of positive total edge weights. Then \(L_A\) is concave for every choice if and only if every two vertex-disjoint edges have the same bias. The conclusion is unchanged if the sign of \(A_{ij}-A_{ji}\) on each edge is prescribed whenever \(\beta_e>0\). This is an exact fixed-bias result for forests, not a classification of arbitrary fixed directed supports on graphs with cycles.

## 1. Hollow triangles

By continuity it suffices to prove this when all off-diagonal entries of the hollow \(3\times3\) matrix are positive. Denote the weights around the two directions of the triangle by \(a,b,c\) and \(u,v,w\), paired as opposite entries \(a,u\), \(b,v\), \(c,w\). Set \(q=t(1-t)\). The characteristic polynomial of \((1-t)A+tA^{\mathsf T}\) has the form
\[
\lambda^3-S(q)\lambda-T(q),\qquad S(q)=S_0+Pq,\quad T(q)=T_0+Qq.
\]
Indeed \(S\) is the sum of the three opposite-entry products, so \(S_0=au+bv+cw\) and \(P=(a-u)^2+(b-v)^2+(c-w)^2\ge0\). Also \(T\) is the sum of the two directed 3-cycle products. It is a polynomial of degree at most three in \(t\), invariant under \(t\mapsto1-t\), hence affine in \(q\). In particular
\[
T_0=abc+uvw,\qquad 4T(1/4)=(a+u)(b+v)(c+w)\ge T_0,
\]
and \(Q\ge-3T_0\).

Write the positive Perron root as \(r(q)\), and let \(B=3r^2-S\) (different from the matrix). Since \(T\ge0\) and \(T=r(r^2-S)\), one has \(B\ge2r^2>0\). Thus the positive root is smooth in \(q\) here, including locally at \(1/4\). The classical Levinger monotonicity on \(0\le t\le1/2\) (also recalled in the published article, p. 202) implies \(r'(q)\ge0\), since \(q\) increases on that interval. Differentiating gives
\[
B r'=Pr+Q,\qquad r''=-2r'\frac{PS+3rQ}{B^2},\qquad
\frac{d^2}{dt^2}r(t(1-t))=-\frac{2r'}{B^2}\left[B^2+(1-4q)(PS+3rQ)\right].
\]
The bracket is nonnegative if \(Q\ge0\). If \(Q<0\), \(Q\ge-3T_0\) implies \((-Q)(1-3q)\le3T\). Using \(P,S\ge0\) and \((1-4q)/(1-3q)\le1\), the bracket is at least
\[
B^2-9rT=(3r^2-S)^2-9r^2(r^2-S)=3r^2S+S^2\ge0.
\]
Concavity for all hollow \(3\times3\) matrices, including reducible and zero matrices, follows by adding positive weights tending to zero at off-diagonal positions and taking the pointwise limit; endpoint inequalities follow by continuity.

## 2. Arbitrary directional weights and possible loops

If \(G\) has any ordinary edge and no forbidden disjoint pair, any two of its edges intersect. A pair of edges \(ij,ik\) forces any remaining edge not incident to \(i\) to be \(jk\). If that edge exists, all other edges lie in the same triangle; otherwise this is a star. With only one edge there is no restriction needed on its two endpoint loops. Every allowed loop vertex must belong to every ordinary edge, so a triangle permits none, and a star with at least two edges permits a loop only at its center. Isolated vertices in these cases carry no loops. With no ordinary edges, \(A\) is diagonal and the function is constant.

For one ordinary edge with endpoint diagonal values \(d_1,d_2\), write \(s=2t-1\) and \(h=(A_{ij}+A_{ji})/2,\ k=(A_{ij}-A_{ji})/2\). Its larger eigenvalue is
\[
\frac{d_1+d_2}{2}+\sqrt{\left(\frac{d_1-d_2}{2}\right)^2+h^2-s^2k^2}.
\]
It is concave (a positive square root of a nonnegative concave function). For a star with center diagonal \(d\), the positive eigenvalue solves \(r(r-d)=\sum_e(h_e^2-s^2k_e^2)\): the leaf equations reduce to this scalar equation for \(0<t<1\). The larger root is again a constant plus the square root of a nonnegative concave quadratic, and endpoints follow by continuity. The hollow triangle is §1. These prove sufficiency.

For necessity, choose a forbidden pair. On its ordinary edge put just one directed entry of weight 1. Its Levinger profile is \(\sqrt{t(1-t)}\). On a disjoint second ordinary edge put both entries equal to a constant \(c\); on a disjoint loop instead put diagonal entry \(c\). All other weights are initially zero, so the profile is the maximum of the two displayed profiles. For example take \(c=\sqrt3/4\); at \(t=3/16,1/4,5/16\) the maximum is \(\sqrt{48}/16,\sqrt{48}/16,\sqrt{55}/16\), respectively. The middle value is strictly less than the mean of the outside values. Choose the missing required edge weights positive and sufficiently small, still zero off the specified support, and optionally make all permitted directions and loops positive too. Spectral-radius continuity preserves this strict three-point violation. More generally \(c=\sqrt{t_0(1-t_0)}\) gives a strict slope jump at any prescribed \(t_0\in(0,1/2)\), and a sufficiently short symmetric three-point test followed by the same perturbation places a violation in every neighborhood of \(t_0\). Reflection provides the other half. This does not claim failure of concavity at the central point or of local second-derivative positivity at the exact prescribed point.

## 3. Fixed-bias forest classifications

For \(0<t<1\) all support entries in the homotopy are positive in both directions. On each tree choose a positive diagonal similarity recursively so that the two entries on an edge become their geometric mean. There are no cycle constraints. The resulting symmetric hollow matrix has edge weights
\[
h_e f_{\beta_e}(s),\qquad f_\beta(s)=\sqrt{1-\beta^2s^2},\quad s=2t-1,\qquad h_e=(A_{ij}+A_{ji})/2>0.
\]
This holds regardless of the signs of the edge biases; spectral radii extend to the endpoints by continuity.

If two vertex-disjoint edges have distinct biases, retain only those two edges first. For an interior \(t_0\in(0,1/2)\), choose their two positive \(h_e\)'s so the profiles \(h_e f_{\beta_e}(2t-1)\) meet at \(t_0\). Their logarithmic derivatives there are \(2\beta_e^2(1-2t_0)/(1-\beta_e^2(1-2t_0)^2)\), strictly ordered by bias. Thus the maximum switches from the smaller slope to the larger, and the symmetric three-point test with small positive spacing has strict Jensen deficit (first order in the spacing). Add all remaining edges with sufficiently small \(h_e>0\), preserving each bias and any prescribed signs. Again continuity at the three points gives a counterexample.

Conversely, suppose disjoint edges share their bias. If there are two or more components with edges, every edge in one is disjoint from every edge in another; hence all edges globally have the same bias. The symmetric matrix is a fixed matrix times a single concave factor. The same applies if all edges merely lie in one tree of diameter at least four: on four successive path edges \(e_1,e_2,e_3,e_4\), the disjoint pairs \((e_1,e_3),(e_1,e_4),(e_2,e_4)\) connect all four; any other edge in a tree meets this path in at most one vertex (or else forms a cycle), so is disjoint from some path edge. Thus these biases also all coincide.

A single nontrivial tree of diameter at most two is a star or single edge and was handled in §2. For diameter three it is a double star (the two endpoints of a central edge, each with a nonempty family of leaves). Opposite-side leaf edges are disjoint, so all leaf-edge biases coincide, while the central bias is arbitrary. Let \(f\) be the factor for leaf edges and \(g\) for the central edge. Compress each family of leaves onto its unit vector parallel to the fixed list \((h_e)\); its orthogonal complement is annihilated. Let \(a,c>0\) be the two norms of those lists and \(b>0\) the central \(h_e\). The resulting symmetric four-vertex path has edge weights \(af,bg,cf\). In its bipartite ordering the off-diagonal block \(W\) has these entries arranged as a real \(2\times2\) bidiagonal with diagonal \(af,cf\). Therefore the top eigenvalue equals the larger singular value of \(W\), namely
\[
\frac{\sqrt{b^2g^2+(a+c)^2f^2}+\sqrt{b^2g^2+(a-c)^2f^2}}2;
\]
this follows from \((\sigma_1\pm\sigma_2)^2=\|W\|_F^2\pm2|\det W|\). Both square roots are concave because their arguments are nonnegative concave quadratics in \(s\). This handles the double star, including endpoint degeneracies by continuity; all-isolated forests give zero.