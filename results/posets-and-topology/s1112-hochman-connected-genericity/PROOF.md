# An open toral-factor obstruction for connected systems

**Theorem.** In the Hausdorff space of nonempty closed shift-invariant subsets of \(Q^{\mathbb Z}\), with \(Q=[0,1]^{\mathbb N}\), there is a topologically mixing connected subshift \(Y\) and a neighborhood \(\mathcal U\) of \(Y\) such that **every connected subshift in \(\mathcal U\) factors onto \(Y\)**. Here \(Y\) is a copy of the hyperbolic cat map on \(\mathbb T^2\). In particular there are no minimal or uniformly rigid connected subshifts in \(\mathcal U\).

This answers both [questions in Hochman's *Genericity and approximation for connected systems*](https://math.huji.ac.il/~mhochman/problems/connected-genericity.pdf) negatively. In the Polish space of topologically weakly mixing **connected** systems, uniformly rigid systems are not generic (they are not even dense), and no minimal isomorphism class is dense. In fact the union of all minimal systems misses a nonempty relatively open set. The ambient parametrization and the broader connected-system questions appear in [Hochman, *Genericity in topological dynamics*, ETDS 28 (2008), §10](https://arxiv.org/pdf/math/0605386#page=46); the precise two questions are on the separate primary page above, still listed on the author's problem page updated in October 2023. No statement that the rigid or minimal sets are meager is needed.

## 1. A cat map has no proper nondegenerate invariant continuum

Use
\[
       A=\begin{pmatrix}2&1\\1&1\end{pmatrix}
\]
acting on \(\mathbb T^2=\mathbb R^2/\mathbb Z^2\). Its orthogonal stable and unstable lines have irrational slopes: a rational eigenline would give a rational eigenvalue, whereas the eigenvalues are \(\lambda=(3+\sqrt5)/2\) and \(\lambda^{-1}\). A sufficiently long segment on either eigendirection is \(\eta\)-dense after projection to the torus, for each \(\eta>0\), independently of the starting point. Indeed the positive ray of an irrational-slope line is dense by irrational circle rotation, so one finite segment is an \(\eta\)-net by compactness; all its translates have the same property.

We first detail a continuum fact, because connected sets need not be path connected. If \(K\subseteq\mathbb T^2\) is compact connected and has two distinct points, choose \(x\in K\) and a closed metric ball centered at \(x\) of radius \(r\) smaller than the injectivity radius and not containing the other point. The component of \(x\) in the compact set \(K\cap\overline B(x,r)\) must meet the sphere. Otherwise we could separate that component from the sphere by a clopen set in \(K\cap\overline B(x,r)\): for each sphere point use a clopen neighborhood of \(x\) excluding it, and take a finite intersection by compactness. Here we use that components are intersections of clopen neighborhoods in a compact metric space. For a short proof of that fact, a disconnected intersection could be covered by disjoint open neighborhoods of its two separated compact pieces; compactness of the complement gives a finite intersection of clopen neighborhoods inside this union, and restriction to the one piece containing \(x\) supplies a further clopen separation, a contradiction. The resulting clopen set avoiding the sphere would be both open and closed in \(K\), and nonempty proper, a contradiction. Thus the component \(C\) hits the sphere, is nondegenerate, and has a compact connected lift to \(\mathbb R^2\) inside a coordinate ball.

If that lift has a nonconstant unstable projection, its projection is an interval of positive length. Under \(A^n\) the interval grows like \(\lambda^n\), while the width in the stable direction shrinks like \(\lambda^{-n}\). Each point of the expanding eigendirection interval is within the shrinking width of a lift point in \(A^n C\), by surjectivity of the interval projection. Thus \(A^n C\) in the torus tends in Hausdorff distance to the entire torus. If instead the unstable projection is constant, the stable projection is nonconstant and the same argument works for \(A^{-n}\). Consequently a nondegenerate compact connected \(K\) with \(A K=K\) is the whole torus. Also \(A\) is topologically mixing: any nonempty open set contains a small unstable segment, whose images for all sufficiently large positive \(n\) are \(\eta\)-dense and hence meet any given target open set.

The continuum expansion ingredient is classical: Kato's continuum-wise full expansiveness theorem for hyperbolic two-dimensional toral automorphisms is cited as Proposition 2.4 of [Kato, *Concerning continuum-wise fully expansive homeomorphisms of continua*, Topology Appl. 53 (1993), 239–258](https://www.sciencedirect.com/science/article/pii/016686419390119X) in [Sakai, *Continuum-wise expansive diffeomorphisms*, p. 376](https://mat.uab.cat/pubmat/fitxers/download/FileType:pdf/FolderName:v41(2)/FileName:41297_04.pdf#page=2). The special case above is included to make the argument independent of a continuum-expansiveness theorem. The claim below concerns varying **phase spaces** in the Hausdorff parametrization, not usual perturbations of a map on a fixed manifold.

## 2. Shadowing as a continuous factor on nearby subshifts

Embed \(\mathbb T^2\) into the first four coordinates of \(Q\) as a product of two circles of radius \(1/4\) centered at \((1/2,1/2)\) in the two coordinate planes, with the remaining coordinates zero. Write \(i:\mathbb T^2\to Q\) for this embedding. On the neighborhood where neither coordinate pair is its center, radial projection of each pair, followed by \(i^{-1}\), defines a continuous map \(R\) into \(\mathbb T^2\) with \(R\circ i={\rm id}\). The orbit embedding
\[
    z\longmapsto (i(A^j z))_{j\in\mathbb Z}
\]
has a compact connected shift-invariant image \(Y\), conjugate to the mixing cat map.

Let \(X\) be any nonempty closed subshift sufficiently Hausdorff-close to \(Y\). Put \(z_j(x)=R(x_j)\) for \(x\in X\). These maps are defined and for any prescribed sufficiently small \(a>0\), by choosing the neighborhood small enough, satisfy
\[
    \operatorname{dist}(z_{j+1}(x),A z_j(x))<a\qquad(x\in X,\ j\in\mathbb Z).
\]
Indeed the two coordinates \(x_0,x_1\) are uniformly close to the corresponding coordinates of one genuine orbit in \(Y\), by Hausdorff closeness, continuity of product projections and continuity of \(R\) on a compact neighborhood of the circles. Apply this to each shift of \(x\) for all \(j\). Conversely, for each torus point \(t\) some \(x\in X\) has \(z_0(x)\) as close as desired to \(t\), using the other direction of Hausdorff closeness.

For \(a\) below the injectivity radius, the difference \(z_{j+1}(x)-A z_j(x)\) has a unique lift \(u_j(x)\in\mathbb R^2\) with norm \(<a\), continuous in \(x\). With \(s,u\) denoting projections onto the stable and unstable lines and \(A_s,A_u\) the respective restrictions, define real corrections
\[
   v_j^s=-\sum_{\ell\ge0} A_s^\ell u_{j-1-\ell}^s,\qquad
   v_j^u=\sum_{\ell\ge0} A_u^{-\ell-1}u_{j+\ell}^u .
\]
They converge uniformly, are continuous and bounded in norm by a fixed constant times \(a\), and satisfy \(v_{j+1}=A v_j-u_j\). Therefore
\[
     \pi_X(x)=z_0(x)+v_0(x)\pmod{\mathbb Z^2}
\]
is continuous and \(\pi_X(\sigma x)=A\pi_X(x)\), since shifting \(x\) increments all the indices. This is the elementary hyperbolic shadowing construction; no choice of a nearest genuine orbit occurs in the definition of \(\pi_X\).

For sufficiently small \(a\) and Hausdorff neighborhood, the image of \(\pi_X\) cannot be one point: take two well-separated fixed test points of the torus, choose nearby zeroth coordinates from \(X\) using the preceding converse, and use the uniform bound on \(v_0\). If \(X\) is connected, its image is then a nondegenerate compact connected subset. Also \(A(\pi_X(X))=\pi_X(X)\) because \(\sigma(X)=X\). Section 1 now gives surjectivity, and composing with the orbit embedding yields the asserted factor onto \(Y\).

## 3. The two obstructions

A factor of a minimal system is minimal, and a factor of a uniformly rigid compact system is uniformly rigid, by uniform continuity of a surjective factor map. The torus is not minimal since the origin is fixed. A nontrivial mixing system cannot be uniformly rigid: along a uniform rigidity subsequence, sufficiently separated nonempty open sets have no transition, contrary to mixing. The relative neighborhood in Hochman's connected weak-mixing space is nonempty because it contains \(Y\). This establishes both negative answers. A targeted primary search did not locate this application to Hochman's question; that does not certify priority.
