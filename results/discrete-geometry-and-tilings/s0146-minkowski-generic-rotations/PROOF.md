# Generic rotations make Minkowski sums of smooth convex bodies smooth

17 December 2026. Research draft, independently checked by two reviewers, including direct comparison with the published construction.

**Theorem.** For any two compact convex bodies \(A,B\subset\mathbb R^n\), \(n\ge2\), with nonempty interiors and \(C^\infty\) boundaries, the set of \(R\in SO(n)\) for which \(R(A)+B\) has \(C^\infty\) boundary contains an open dense subset of full Haar measure. Neither strict convexity nor positive curvature is required.

This gives a negative answer in every dimension to Question 1.5 of Belegradek–Jiang, [*Smoothness of Minkowski sum and generic rotations*](https://arxiv.org/pdf/1607.02753#page=4), J. Math. Anal. Appl. 450 (2017), 1229–1244, [published DOI](https://doi.org/10.1016/j.jmaa.2017.01.088). It also implies that the planar generic failure claimed in their Theorem 1.4 cannot hold as stated. The issue with the particular construction is identified in §3. This does not dispute known examples of loss of smoothness at a **particular** rotation, nor their local smoothing results, in particular Lemma 2.2.

## 1. Transverse Gauss maps and smoothness of the actual sum

Let \(\nu_A,\nu_B\) denote the outward Gauss maps, well-defined and smooth on the boundaries of the bodies, flat faces included. Consider
\[
 {\cal E}=\{(R,a,b)\in SO(n)\times\partial A\times\partial B:
                  R\nu_A(a)=\nu_B(b)\},
 \qquad \pi(R,a,b)=R .
\]
The defining map \((R,a,b)\mapsto(R\nu_A(a),\nu_B(b))\) is transverse to the diagonal of \(S^{n-1}\times S^{n-1}\), because varying R alone gives every first-component tangent to \(S^{n-1}\) while fixing the second. Thus \({\cal E}\) is a compact smooth manifold. Sard's theorem applied to \(\pi\) gives a Haar-null set of critical values. That set is compact because the critical points form a closed set in the compact manifold \({\cal E}\); hence its complement is open, dense and Haar full.

Fix a regular rotation \(R\) and a matching pair; write \(\theta=R\nu_A(a)=\nu_B(b)\). View the Gauss derivatives \(H_A=D\nu_{R(A)}|_{Ra}\) and \(H_B=D\nu_B|_b\) as endomorphisms of the common tangent space \(\theta^\perp\) by Euclidean translation of tangent vectors. A tangent to \({\cal E}\) at this pair satisfies
\[
 H_Au-H_Bv=-X\theta,\qquad X=\dot R R^{-1}\in\mathfrak{so}(n),
\]
with \(u\) the rotated boundary tangent from a and \(v\) the boundary tangent from b. Since \(X\theta\) sweeps \(\theta^\perp\), surjectivity of \(D\pi\) at every such pair is exactly \(\operatorname{im}H_A+\operatorname{im}H_B=\theta^\perp\). In coordinates where the common supporting plane is horizontal and outward normal is downward, the two boundaries are local lower graphs f,g, with \(f(0)=g(0)=0\), first derivatives zero, and \(H_A=D^2f(0)\), \(H_B=D^2g(0)\). They are Euclidean symmetric positive semidefinite by convexity. Thus the image condition is equivalent to no common kernel, or
\[
 H_A+H_B>0. \tag{1}
\]

Every boundary point c of \(R(A)+B\) has a matching decomposition \(c=p+q\), obtained by choosing any supporting normal at c and splitting c by the definition of the sum; equality in the two support-function upper bounds forces both summands to support that normal. Each individual smooth boundary has a unique normal at its support point. We first show global uniqueness of the decomposition at c. Another \(p'+q'=c\) must support the very same normal (apply equality in those bounds again). Thus \(p_s=p+s(p'-p)\) and \(q_s=q-s(p'-p)\) remain on the two respective support faces for \(0\le s\le1\). In the graph coordinates \(f(su)=g(-su)=0\) for small nonnegative s, where \(u=p'-p\in\theta^\perp\). By smoothness the two second derivatives along the line vanish. As the Hessians are positive semidefinite this puts u in both kernels, contrary to (1) unless \(u=0\).

Translate the matching points to the origins of their graph coordinates. The bottom height h of the sum over horizontal x near 0 exists by compactness and lies between 0 and \(f(x)\), because the supporting plane is at height zero and \((x,f(x))+(0,0)\) belongs to the sum. Both the projection's interior and a uniform positive vertical interval in the sum above this graph near 0 follow already from the local epigraph of \(R(A)\) added to the fixed point of B. Thus h represents precisely the sum boundary near c and \(h(x)\to0\). Any decomposition of \((x,h(x))\) for \(x\to0\) converges to the unique one at c by compactness. Consequently for small x it takes place in the local graphs: an interior point above a local bottom graph could be lowered, contradicting the definition of h. Therefore
\[
 h(x)=\min_y(f(y)+g(x-y))
\]
with the minimizing y near 0. The derivative in y of the stationarity equation \(\nabla f(y)-\nabla g(x-y)=0\) is invertible at \(x=y=0\) by (1). The implicit function theorem gives a unique \(C^\infty\) solution y(x) nearby, proving the claim for h and hence for every boundary point. This uses exactly the Hessian-sum version of Belegradek–Jiang's Lemma 2.2, not the stronger sufficient condition in their Theorem 1.1 that one entire Hessian be positive definite.

Equivalently, the fixed-regular-R matching manifold \({\cal E}_R\) has dimension \(n-1\), with tangent \(H_Au=H_Bv\). The addition map has injective derivative there, because \(u+v=0\) implies \((H_A+H_B)u=0\). The global uniqueness above makes this compact immersion an embedding with image exactly the sum boundary, a second way to finish. The 1-dimensional body case, omitted from the statement, is immediate for intervals.

## 2. Independent planar obstruction to the stated construction

Parameterize a smooth convex plane boundary by arclength. A zero of its smooth curvature function is either isolated or flat to all orders: a first nonzero Taylor coefficient at a zero would give no other zero nearby. There are at most countably many isolated zeros. The remaining flat locus \(E\) is compact, since simultaneous vanishing of all curvature derivatives is closed. All positive-order derivatives of the Gauss map also vanish at every point of E, by \(\nu'=\pm\kappa J\nu\) and its differentiated versions. Given an integer m, Taylor with uniformly bounded remainder on a compact arclength parameter chart implies that the Gauss image of a length-\(\delta\) interval meeting E is contained, on E, in a diameter-\(O_m(\delta^m)\) spherical arc. Covering by \(O(\delta^{-1})\) intervals proves that the flat Gauss image is coverable at radius \(\rho\) by \(O_m(\rho^{-1/m})\) arcs for every m. It has upper box dimension zero.

Write the planar normal circle multiplicatively. The product of two such flat Gauss images (one inverted) can be covered at scale \(\rho\) using \(O_m(\rho^{-2/m})\) arcs, hence has Hausdorff dimension zero. The other contributions to \(Z_B Z_A^{-1}\), where \(Z_A,Z_B\) are the full zero-curvature Gauss images, are countable unions of translations of a flat Gauss image and a countable product of isolated images. These have Hausdorff dimension zero as well. Thus the exceptional rotation-angle set \(Z_B Z_A^{-1}\) is compact of Hausdorff dimension zero. Outside it the two zero-curvature images are disjoint; the original paper's positive one-Hessian theorem already proves smoothness there. This planar argument independently contradicts generic nonsmoothness, and in the plane obtains also the Hausdorff-dimension bound on possible exceptions.

## 3. The specific incompatible step in §5 of the original paper

On printed pp. 16–17 of the [primary PDF](https://arxiv.org/pdf/1607.02753#page=17), the last argument in §5 claims that the Gauss-angle Cantor set can be realized by choosing the small hinge angles \(\gamma_m\) while arranging the two surviving intervals at every generation to each have length at least one third of their parent. That ratio is used to make \(Z_f Z_f^{-1}\) fill the circle. The angle choice is not compatible with the hypotheses and derivative bounds of their Lemma 4.4; making each new angle small is not free once a fixed total turning must be supplied by all generations.

Here is a direct check in their notation. In the level-m smoothing, the horizontal interval is \([-d_m,d_m]\), the endpoint slopes are \(-\tan\gamma_m,+\tan\gamma_m\), and the second derivative vanishes at the left endpoint because the model is infinitely flat there (Lemma 4.4 and its proof, printed pp. 11–12). Already their uniform \(C^3\) bound forces by Taylor
\[
 2\tan\gamma_m\le \tfrac12\sup |F_m'''|\,(2d_m)^2=O(d_m^2).
\]
Their finite total hinge length condition \(\sum_m2^m(l_m+r_m)<\infty\), with \(2d_m\le l_m+r_m\), entails \(d_m=O(2^{-m})\), hence \(\gamma_m=O(4^{-m})\). (Their full derivative bounds force even faster-than-any-geometric decay.) At generation j there are at most \(O(2^j)\) removed angular intervals of length \(O(\gamma_j)\). If the final Gauss-angle Cantor set is null, as it must be for zero-curvature normals of a smooth plane curve by Sard, the total length surviving generation m equals the sum of the subsequent removed lengths. It is therefore \(O(\sum_{j>m}2^j4^{-j})=O(2^{-m})\). The chosen one-third lower ratio instead forces total surviving length to be at least a fixed positive constant times \((2/3)^m\), impossible. This argument is independent of the first-generation index convention. If the angle choices leave a positive-measure residual set instead, they cannot give a zero-curvature Gauss image at all.

Thus the claimed simultaneous choice of the angular Cantor thickness and the uniform smooth, finite-length hinge construction already fails. The independent dimension-zero planar argument in §2 does not rely on inspecting the construction. We have not found a corrigendum for this paper or an earlier generic-transversality correction; the title-, theorem-, and question-specific searches and default-branch catalog searches in Kiwi/Cinna returned no such correction. The above proof uses the standard Sard theorem and, for the local part, expressly credits the authors' own Hessian-sum argument. [Ramshaw–Basch, *Orienting Transverse Fiber Products*, §3.2, pp. 39–40](https://shiftleft.com/mirrors/www.hpl.hp.com/techreports/2009/HPL-2009-144.pdf#page=51) already model the planar Minkowski boundary using a Gauss-map fiber product under a transversality hypothesis; the generic-rotation assertion and the all-dimensional smoothness conclusion are the scope here. Nothing here says that the sum is smooth for every rotation.
