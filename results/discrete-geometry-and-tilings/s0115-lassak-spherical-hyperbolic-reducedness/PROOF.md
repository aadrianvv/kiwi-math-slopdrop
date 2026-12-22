# Classification of all reduced spherical simplices

**Theorem.** A full-dimensional spherical simplex in \(S^d\), \(d\ge2\), is reduced if and only if either it is the spherical orthant, of thickness \(\pi/2\), or it is an orthogonal join of spherical intervals and regular spherical triangles of one common thickness \(w\in(0,\pi/2)\). A single regular triangle is allowed in dimension two. In particular at fixed subcritical \(w\) the isometry types in \(S^d\) are indexed exactly by the nonnegative solutions \(2a+3b=d+1\): \(a\) interval blocks and \(b\) triangle blocks.

This is the necessity upgrade to the [orthogonal-join and thickness-range theorem](lassak-reduced-spherical-simplices-and-orthogonal-joins.md), which answers the simplex question in [Lassak, *Width of spherical convex bodies*, printed p.566](https://link.springer.com/content/pdf/10.1007/s00010-013-0237-3.pdf#page=12) and in [survey Problem 7](https://arxiv.org/pdf/2012.13652v3#page=31). [Han's prior polytopal existence construction](https://link.springer.com/article/10.1007/s00025-024-02159-7) and the upper bound \(\pi/2\) remain credited there. The two-dimensional special case is already [Lassak, *Reduced spherical polygons* (2015), Corollary 3.4](https://www.impan.pl/shop/en/publication/transaction/download/product/86812#page=6). This is a classification of simplices, not of general spherical polytopes.

## 1. Disjoint supports and a vertex witness

Let \(K\) be a reduced spherical simplex with vertices \(x_1,\ldots,x_n\), \(n=d+1\), and subcritical thickness \(w\). The vectors \(x_i\) are unit and linearly independent. Their Gram matrix \(G\) is entrywise nonnegative by [Lassak's diameter bound for reduced bodies of thickness at most \(\pi/2\), survey Theorem 20](https://arxiv.org/pdf/2012.13652v3#page=28). Put \(D=K^\circ\), \(\mu=\cos w\in(0,1)\) and \(s=\sin w\). Then \(\min_{p,q\in D}p\cdot q=-\mu\). For any point of \(K\), its support here means the indices of its positive coefficients in the \(x_i\)-basis.

Let \(\lambda\) be the largest dot product of two unit points \(x,y\in K\) with disjoint supports. The maximum exists by taking the finite union over pairs of disjoint index sets and is \(<1\) by independence of the rays. At a maximizer, for an index active in \(x\), adding a small signed multiple of \(x_j\) to \(x\) and renormalizing is allowed, and gives
\[
  x_j\cdot y=\lambda\,x_j\cdot x.
\]
There is the swapped identity for an index active in \(y\). At an unused index the two one-sided derivatives for adding \(x_j\) to either point are nonpositive. Their sum \((1-\lambda)x_j\cdot(x+y)\) is nonnegative, so both vanish, and \(x_j\) is orthogonal to both points. Consequently \(y-\lambda x\) and \(x-\lambda y\) have nonnegative dot products with every \(x_j\): this is equality on the corresponding active or unused set, and on the other active set follows from the swapped derivative identity and \(G\ge0\). Normalizing gives two points of \(D\) with dot product \(-\lambda\). This proves \(\lambda\le\mu\).

For each vertex \(x_i\), [Lassak's extreme-point minimum-lune theorem, Theorem 4](https://link.springer.com/content/pdf/10.1007/s00010-013-0237-3.pdf#page=11) gives points \(p,q\in D\) with \(p\cdot q=-\mu\) and \(x_i=(q+\mu p)/s\). The other center \(y_i=(p+\mu q)/s\) lies in \(K\): at the minimum, differentiating \(p\cdot (q+t z)/|q+t z|\) for \(z\in D\) and \(t\ge0\) gives \((p+\mu q)\cdot z\ge0\), and positive-cone bipolarity applies. It is unit and \(x_i\cdot y_i=\mu\). If \(\widetilde d_j\) is the dual basis to \(x_j\), then the polar cone is their positive span. The equality \(q\cdot x_i=s>0\) means \(\widetilde d_i\) is active in \(q\), so the same derivative with \(z=\widetilde d_i\) vanishes (both variation signs are allowed). Thus \(y_i\cdot\widetilde d_i=0\). Its support is disjoint from \(\{i\}\), proving \(\lambda=\mu\), and \((x_i,y_i)\) is an actual maximizer for every \(i\).

## 2. Positive Gram blocks and their dimensions

Apply the active and unused index conclusions of §1 to \((x_i,y_i)\). Every active \(j\) in \(y_i\) has
\[
              x_i\cdot x_j=\mu\,y_i\cdot x_j>0,
\]
because the corresponding coefficient is positive and all Gram entries are nonnegative. Every unused \(j\ne i\) is orthogonal to both \(x_i\) and \(y_i\), hence to every active vertex of \(y_i\). It follows that \(y_i\) uses exactly the positive-dot neighbors of \(i\), and that there are no positive Gram entries between a neighbor and a nonneighbor of \(i\) distinct from \(i\). Therefore the positive-dot graph is a disjoint union of cliques, and their spans are mutually orthogonal. No vertex is isolated, since \(y_i\) is nonempty and \(\mu>0\).

Fix a clique of size \(m\ge2\); all matrices below are restricted to this block. Stationarity gives \(P_{\operatorname{span}(x_j:j\ne i)}x_i=\mu y_i\) for each block vertex \(i\), with every coefficient of \(y_i\) on the other vertices strictly positive. Its squared orthogonal residual is \(1-\mu^2\). Thus the reciprocal basis vectors \(\widetilde d_i\) have common squared norm
\[
                    C=(1-\mu^2)^{-1}.
\]
Indeed the reciprocal vector equals \((x_i-\mu y_i)/(1-\mu^2)\). In particular all off-diagonal entries of the reciprocal Gram \(G^{-1}\) are negative, because its \(i\)-th column gives the coefficients of \(\widetilde d_i\) in the \(x_j\)-basis. Put \(H=G^{-1}/C\), the Gram matrix of the unit dual rays \(d_i=\widetilde d_i/\sqrt C\), and \(E=H^{-1}=CG\). Then \(H\) is positive definite with diagonal \(1\) and strictly negative off-diagonal entries \(-b_{ij}\), while \(E\ge0\) entrywise and \(E_{ii}=C\).

Suppose \(m\ge4\). Choose \(i,j\) attaining the minimum \(b=\min_{i\ne j}b_{ij}>0\). Testing \(H\) against the all-ones vector gives \(b<1/(m-1)\). From \(HE=I\) we have for any \(k\ne j\), \(E_{kj}=\sum_{\ell\ne k} b_{k\ell}E_{\ell j}\ge b_{kj}C\). In particular
\[
  g:=E_{ij}\ \ge\ C\,[b+(m-2)b^2],\qquad
  (1-b)(C+g)>C,
\]
where the final excess after dividing by \(C\) is at least \(b^2[(m-3)-(m-2)b]>0\).

Here is a direct polar pair contradicting the purported diameter. Partition the block into \(A=\{i,j\}\) and its complement \(B\), write \(W=-H_{AB}\), and take \(u=(1,1)^{\mathsf T}\), \(v=H_{BB}^{-1}W^{\mathsf T}u\). All entries of \(v\) are positive: \(H_{BB}=I-M\) for a symmetric nonnegative matrix \(M\), whose spectral radius is \(<1\) by positive definiteness and \(|z^{\mathsf T}Mz|\le |z|^{\mathsf T}M|z|\) with coordinatewise absolute value, so its inverse has the nonnegative Neumann series. The unit normalizations of \(\sum_{k\in A}u_kd_k,\sum_{k\in B}v_kd_k\) lie in \(D\) and have negative dot product. Its square is
\[
 \frac{u^{\mathsf T}W H_{BB}^{-1}W^{\mathsf T}u}{u^{\mathsf T}H_{AA}u}
 =1-\frac{u^{\mathsf T}(E_{AA})^{-1}u}{u^{\mathsf T}H_{AA}u}
 =1-\frac{1}{(1-b)(C+g)}
 >1-\frac{1}{C}=\mu^2 .
\]
The middle step is the Schur-complement inverse identity; in the last evaluation \(u\) is the common eigenvector of \(H_{AA}\) and \(E_{AA}\) with eigenvalues \(1-b\) and \(C+g\), respectively. This is impossible by the definition of \(\mu\), so every block has size two or three.

In a three-vertex block, equality of the three diagonals of \(H^{-1}\) makes \(1-b_{12}^2,1-b_{13}^2,1-b_{23}^2\) equal by cofactors. All \(b_{ij}>0\), so \(H\) and \(G\) have constant off-diagonal entries and the triangle is regular. In a two-vertex block the factor is a spherical interval. The equal-thickness join criterion (or the retained polar witnesses) gives thickness exactly \(w\) in each block. The converse, the orthant endpoint, and the impossibility of a greater thickness are proved in the linked companion. Each factor is unique at fixed \(w\) up to isometry (the regular triangle's polar cosine is strictly monotone in its common pairwise polar dot product). The positive Gram components recover the sizes intrinsically, proving the claimed enumeration.

## Reviewed companion from the December campaign

Verified fixed-width reduced vertex-transitive hyperbolic simplex family. Uses already-admitted inverse-Gram formula/transitivity criterion in S0115 companion. Fourier plane flatten complementary d−2, Gram inverse mask asymptotic yields unique width and 1−r²~C_w ε²; volume pullback barycentric corner bound t^(d−3)/2 integrable and determinant ε^(d−2) gives c_d independent w. Diameter vertex distances asymptotic. Böröczky–Freyer–Sagmeister prior zero volume for arbitrary width≥w, new narrower reduced exact-width class. See [boroczky-freyer-sagmeister-hyperbolic-isominwidth-reduced-simplices](supporting/boroczky-freyer-sagmeister-hyperbolic-isominwidth-reduced-simplices.md).
