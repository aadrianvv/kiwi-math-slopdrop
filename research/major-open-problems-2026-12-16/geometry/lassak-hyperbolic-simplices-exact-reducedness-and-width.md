# Reduced hyperbolic simplices and the failure of the minimum-chord conjecture

**Theorem.** Let \(T\subset\mathbb H^d\), \(d\ge2\), be a compact full-dimensional simplex, with its future unit hyperboloid vertices \(x_1,\ldots,x_n\), \(n=d+1\). Use **minimal Lassak width**, not the other hyperbolic width conventions. Put \(G_{ij}=\langle x_i,x_j\rangle_L=-\cosh d(x_i,x_j)\), \(J=G^{-1}\), and
\[
  M=\max_{\varnothing\ne S\subsetneq[n]} {\bf1}_S^{\mathsf T}J{\bf1}_S .
\]
Then \(\sinh w(T)=M^{-1/2}\). The simplex is reduced if and only if **for each** \(i\) **some** maximizing \(S\) either contains \(i\) or has complement precisely \(\{i\}\). In particular all vertex-transitive hyperbolic simplices are reduced. In every \(d\ge3\), both regular and nonregular reduced simplices exist at each prescribed positive thickness. In particular **regular hyperbolic tetrahedra are reduced**, contrary to Lassak's Remark 2, and **none** of their minimum-width supporting planes has a perpendicular chord of length equal to the width. This refutes the uniqueness/existence conjecture immediately following that remark.

This is a hyperbolic companion to the [spherical simplex classification](lassak-reduced-spherical-simplices-full-classification.md), not an inference about Euclidean existence. [Lassak (2024), §2, Corollaries 1–2 and the following discussion](https://link.springer.com/article/10.1007/s00013-024-02009-6#Sec2) already treats regular hyperbolic triangles (and proves those are the only reduced triangles), and mentions some reduced hyperbolic crosspolytopes. [Böröczky–Freyer–Sagmeister](https://arxiv.org/pdf/2502.04427#page=16) give reduced rhombi. We use their exact Lassak-width convention and do not claim first hyperbolic reduced polytopes. The inverse-Gram criterion and the higher-dimensional simplex scope are the additions here. The exact opposed statement and ensuing chord conjecture are in [Lassak, *Width of convex bodies in hyperbolic space*, arXiv:2306.04412v4, Remark 2 and the following paragraph, pp.10–11](https://arxiv.org/pdf/2306.04412v4#page=10). Section 4 explains the discrepancy without changing the definition of width.

## 1. The strip optimization

Use Lorentz signature \((d,1)\) with hyperboloid norm squared \(-1\). If a nonzero spacelike vector \(p\) has \(\langle p,p\rangle_L=Q>0\), its hyperplane consists of \(x\) with \(\langle p,x\rangle_L=0\). On the positive side, signed distance has hyperbolic sine \(\langle p,x\rangle_L/\sqrt Q\). Thus the strip defined by \(0\le \langle p,x\rangle_L\le1\) has width \(\operatorname{arsinh}(1/\sqrt Q)\). [Böröczky–Freyer–Sagmeister, Definition 2.25 and its remark](https://arxiv.org/pdf/2502.04427#page=13) give precisely the equality between minimal Lassak width and the infimum of all enclosing strips bounded by a hyperplane and its equidistant hypersphere. This applies to every convex body used below, including truncations. For a convex combination of future unit vertices, its Lorentz norm is \(\sqrt{-\langle x,x\rangle_L}\ge1\), and normalizing that combination describes the hyperbolic convex hull. Hence the lower bound zero and upper bound one on all vertex evaluations persist on their hull; an upper evaluation of one is attained only at a vertex if all others are at most one. For a direct check that free strips and supporting strips give the same optimum, suppose all vertex evaluations of a feasible spacelike \(p\) are positive. Choose any unit future vertex \(x_j\) and add \(t x_j\) until the first evaluation is zero. This happens at \(0<t\le\langle p,x_j\rangle_L\), since \(\langle x_i,x_j\rangle_L=-\cosh d(x_i,x_j)\). The upper constraints persist and the norm squared increases by \(2t\langle p,x_j\rangle_L-t^2>0\). Thus an optimizing strip supports the polytope, and [Lassak's own Propositions 1–2](https://arxiv.org/pdf/2306.04412v4#page=5) identify its width with the maximum distance from its supporting hyperplane.

The Lorentz dual basis \(d_i\) to \(x_i\) has Gram \(J\). In the coordinates \(a_i=\langle p,x_i\rangle_L\), \(p=\sum_i a_i d_i\) and \(Q(a)=a^{\mathsf T}Ja\). All \(J_{ii}>0\): \(d_i\) is nonzero and orthogonal to the span of the other vertices, which contains a timelike vector. The maximum over the cube \(0\le a_i\le1\) is therefore positive and achieved only at binary vectors, by strict convexity in each separate coordinate. The all-ones vector cannot maximize: if \(p\) has these evaluations, adding \(t x_1\) for small positive \(t\) keeps the evaluations in \([0,1]\) and changes its norm squared by \(2t-t^2>0\). The all-zero vector is not maximal either. Maximizing over the cube gives exactly the formula for \(M\).

## 2. Cutting a vertex and both directions of the criterion

Fix \(i\). For \(\varepsilon>0\) small truncate \(x_i\) by keeping \(x_j\) for \(j\ne i\) and the edge points
\[
  z_{ij}=\frac{(1-\varepsilon)x_i+\varepsilon x_j}{N_{ij}},\qquad
  N_{ij}=\sqrt{1+2\varepsilon(1-\varepsilon)(\cosh d(x_i,x_j)-1)}>1 .
\]
This is a single convex cut: in the affine section of the vertex cone by the linear functional equal to \(1\) on every \(x_j\), cut off the corner with \(i\)-th barycentric coordinate greater than \(1-\varepsilon\), then renormalize onto the hyperboloid. Every compact subbody omitting \(x_i\) is contained in this truncation for sufficiently small \(\varepsilon\). The feasible evaluation vectors for strips containing the truncation are exactly
\[
  0\le a_j\le1,\qquad
  0\le(1-\varepsilon)a_i+\varepsilon a_j\le N_{ij}\qquad(j\ne i).
  \tag{1}
\]
As before, its minimal Lassak width is obtained from the maximum \(Q\) over (1).

Suppose a maximizing binary vector has \(a_i=1\). Holding its other coordinates fixed while increasing \(a_i\) slightly is feasible in (1), since every upper cut inequality was strict and all lower ones have slack at this coordinate. The objective strictly increases: the derivative with respect to \(a_i\) at \(1\) is at least \(J_{ii}>0\), by the binary maximum and the strict quadratic coefficient on the whole coordinate segment. If instead a maximizing vector has \(i\) as its sole zero, hold all other coordinates at \(1\) and decrease \(a_i\) a little, for instance to \(-\varepsilon/(1-\varepsilon)\). This is feasible and again strictly increases \(Q\), since the derivative at \(0\) is at most \(-J_{ii}<0\). Consequently in either case the truncation strictly lowers width. If every vertex has one such witness, any proper convex subbody omits a vertex and lies in one of these strictly thinner truncations. The monotonicity of Lassak width (also in the cited Lemma 2.26) proves reducedness.

For necessity, suppose all maximizing vectors have \(a_i=0\) and at least one other zero. The sets (1) are compact for small \(\varepsilon\), uniformly bounded, and their limit points as \(\varepsilon\downarrow0\) belong to the original cube. If improving feasible vectors for arbitrarily small \(\varepsilon\) existed, pass to a subsequence converging to a maximizing binary vector \(a^*\). Choose \(k\ne i\) with \(a_k^*=0\). Eventually \(a_i<1\), \(a_k<1/2\), and \(a_i<0\) is necessary for improvement, since otherwise the vector already belongs to the cube. Put \(\bar a_i=0\) and leave all other entries unchanged. The constraint at \(z_{ik}\) gives \(|a_i|\le \varepsilon a_k/(1-\varepsilon)\). A bounded derivative of \(Q\) on a fixed neighborhood of the cube gives \(Q(a)\le Q(\bar a)+C_0|a_i|\). But the exact quadratic chord formula in coordinate \(k\), keeping \(\bar a_i=0\), gives
\[
  Q(\bar a)\le (1-a_k)M+a_k M-J_{kk}a_k(1-a_k)
       \le M-\tfrac12 J_{kk}a_k .
\]
This dominates the allowed increase for all sufficiently small \(\varepsilon\), a contradiction. Thus a small proper truncation preserves the width (the original cube is feasible in (1)), and \(T\) is not reduced. This compactness proof applies at every maximizer, including ties.

## 3. Geometric examples at every prescribed width

A vertex-transitive simplex has a maximizing nonempty mask, and its isometry translates put each vertex into a maximizing mask. For a regular edge length \(\ell>0\) put \(c=\cosh\ell\) and \(k=\lfloor n/2\rfloor\). Then \(G=(c-1)I-c{\bf1}{\bf1}^{\mathsf T}\); for a mask of cardinality \(j\),
\[
  {\bf1}_S^{\mathsf T}J{\bf1}_S
      =\frac{j}{c-1}\left(1-\frac{cj}{1+(n-1)c}\right).
\]
Its maximizing cardinality is \(k\): the real vertex of the strictly concave quadratic in \(j\) is \((n-1)/2+1/(2c)\). At \(j=k\) this decreases strictly from infinity to zero as \(c\) increases from \(1\) to infinity (both positive factors \(1/(c-1)\) and \(1-ck/(1+(n-1)c)\) decrease). Hence regular reduced simplices realize all positive widths.

When \(n\ge4\), modify \(G\) by subtracting a fixed sufficiently small positive \(\eta\) in the two cyclic-neighbor positions of each row, keeping the diagonal \(-1\). The perturbed Gram remains of inertia \((n-1,1)\) and has pairwise inner products less than \(-1\), so a Lorentz realization has all its unit timelike vectors in the same sheet (reverse the time orientation if needed) and independent. It is an actual compact simplex. Cyclic permutation of its basis vectors preserves the Gram, hence supplies a vertex-transitive hyperbolic isometry group. It is not regular since cyclic neighbors and nonneighbors have different lengths. For a chosen target width, first bracket it by regular values at two positive edge lengths; then take \(\eta>0\) uniformly small enough to preserve inertia and both strict endpoint inequalities throughout this compact interval. Continuity of the width, also immediate from the finite formula, gives a nonregular reduced simplex at the exact target. No such assertion is made for triangles or for a different hyperbolic width notion.

## 4. The regular tetrahedron and Lassak's two statements

The opposite reducedness claim appears in [Lassak's published article, *Results in Mathematics* **79** (2024), 111](https://link.springer.com/article/10.1007/s00025-023-02102-2); the formulas and the subsequent conjecture can also be inspected directly in [arXiv v4, §5, pp. 10–11](https://arxiv.org/pdf/2306.04412v4#page=10).

For \(n=4\), the maximum is attained exactly at two-element masks. A plane through two vertices of an edge, at equal maximal distance from the remaining two, has squared hyperbolic sine of width \(1/M_2\); a facet plane has \(1/M_1\). With \(c=\cosh\ell>1\) these are
\[
  \sinh^2 w_{\rm edge}=\frac{(c-1)(1+3c)}{2(1+c)}
  \quad<\quad
  \sinh^2 w_{\rm facet}=\frac{(c-1)(1+3c)}{1+2c}.
\]
They also follow from Lassak's Examples 3–4, equations (1)–(2). The comparison of these two widths in Remark 2 does not justify its conclusion of non-reducedness: the lesser, edge-supported width is the thickness, and cutting off either of its far vertices strictly lowers that thickness. Explicitly, in a minimum mask \(a_1=a_2=1,\ a_3=a_4=0\), cut \(x_1\). All \(N_{1j}>1\) in (1), including the edge to the other far vertex \(x_2\). Increase \(a_1\) by a sufficiently small \(\eta>0\). The cut evaluations still lie in \([0,1]\), while
\[
                   Q(a+\eta e_1)=M+\eta M+\eta^2J_{11}>M,
\]
because \((Ja)_1=(Ja)_2=M/2\). The same holds for any vertex by symmetry. It is the strict Lorentz normalization of each new edge point that supplies the upper slack; it does not occur for straight affine interpolation in Euclidean space.

The conjecture immediately after Remark 2 asks for a unique perpendicular chord of length \(\Delta(R)\) at each minimum-width supporting plane of a reduced body. In the regular tetrahedron, label the zero vertices \(x_3,x_4\) and the far vertices \(x_1,x_2\) for any such plane \(H\), with spacelike pole \(p\). Then \(H\cap T\) is the edge spanned by \(x_3,x_4\), and the only points at the width from \(H\) are the two far vertices: normalizing any nontrivial positive convex combination strictly decreases its evaluation from the upper bound. But \(v=x_1-x_2\) satisfies \(\langle v,p\rangle_L=\langle v,x_3\rangle_L=\langle v,x_4\rangle_L=0\), while \(\langle v,x_1\rangle_L=c-1\ne0\) and \(\langle v,x_2\rangle_L=1-c\ne0\). The perpendicular projection of \(x_j\) onto \(H\) is proportional to \(x_j-\langle x_j,p\rangle_Lp/\langle p,p\rangle_L\), so for \(j=1,2\) it retains a nonzero dot product with \(v\). Neither foot is on the supporting edge. There is therefore no such chord, not just a failure of uniqueness.
