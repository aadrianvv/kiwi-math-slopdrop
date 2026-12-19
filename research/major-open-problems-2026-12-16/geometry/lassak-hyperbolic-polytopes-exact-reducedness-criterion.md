# A finite exact reducedness criterion for hyperbolic polytopes

**Theorem.** Let \(K\subset\mathbb H^d\), \(d\ge2\), be a compact full-dimensional polytope, with future unit hyperboloid vertices \(x_1,\ldots,x_N\). This concerns **Lassak width**. Put
\[
  \mathcal N=\{p:0\le \langle p,x_j\rangle_L\le1\quad(1\le j\le N)\},
  \qquad M=\max_{\mathcal N}\langle p,p\rangle_L .
\]
Then \(\sinh w(K)=M^{-1/2}\). All maximizers are vertices of \(\mathcal N\). For a maximizing pole \(p\), write \(Z(p)=\{j:\langle p,x_j\rangle_L=0\}\) and \(F(p)=\{j:\langle p,x_j\rangle_L=1\}\). The polytope \(K\) is reduced if and only if for every \(i\) at least one maximizing \(p\) satisfies one of:
1. \(Z(p)=\{i\}\).
2. \(i\in F(p)\), and there exists \(v\ne0\) such that
\[
 \langle p,v\rangle_L\ge0,\quad
 \langle v,x_j\rangle_L\ge0\ (j\in Z(p)),\quad
 \langle v,x_j\rangle_L\le0\ (j\in F(p)\setminus\{i\}).
 \tag{1}
\]
If \(F(p)=\{i\}\), condition 2 is automatic. Otherwise (1) is equivalent to weak separation, by a hyperplane **inside the minimum supporting plane**, of its supporting vertices from the orthogonal projections of its other farthest vertices. Touching is allowed.

This is the general-polytopal companion to the [exact simplex criterion and tetrahedron correction](lassak-hyperbolic-simplices-exact-reducedness-and-width.md). [Lassak 2024](https://link.springer.com/article/10.1007/s00013-024-02009-6#Sec2) gives the ordinary odd-gon criterion and notes reduced rhombi and some hyperbolic crosspolytopes; [Böröczky–Freyer–Sagmeister](https://arxiv.org/pdf/2502.04427#page=16) give particular reduced rhombi. We use the same minimal Lassak width and separate this characterization from their examples and isominwidth results. The [Sagmeister 2024 slides, p.11](https://dgd.math.bme.hu/presentations/Sagmeister.pdf#page=11) discuss those long rhombi and crosspolytopes, not an unrestricted criterion.

## 1. Strip normals and strict tangent decrease

Use Lorentz signature \((d,1)\). For a spacelike \(p\), the strip \(0\le\langle p,x\rangle_L\le1\) has width \(\operatorname{arsinh}(1/\sqrt{\langle p,p\rangle_L})\). Future unit hyperbolic convex hull points are normalized positive convex combinations; the normalization divides by a number at least one. Thus nonnegative vertex evaluations bounded by one give exactly the enclosing-strip conditions. The vertices span the vector ambient space, so \(\mathcal N\) is compact. A supporting plane of a full-dimensional body supplies a nonzero spacelike feasible pole after scaling. This gives \(M>0\) and the displayed width formula from [the enclosing-strip characterization of minimal Lassak width](https://arxiv.org/pdf/2502.04427#page=13). Equivalently, if all evaluations of an optimizing \(p\) were strictly positive, moving \(p\) slightly towards any future unit vertex decreases all evaluations while strictly increasing \(\langle p,p\rangle_L\); a maximizer therefore supports. Some evaluation must also equal one, since otherwise scaling up improves the norm. Hence \(Z(p),F(p)\) are both nonempty at any maximizer.

Let
\[
   \mathcal T_p=\{v:\langle v,x_j\rangle_L\ge0\ (j\in Z(p)),
                  \ \langle v,x_j\rangle_L\le0\ (j\in F(p))\}.
\]
It is the feasible tangent cone: every fixed \(v\in\mathcal T_p\) can be followed for a sufficiently short positive step, because there are only finitely many inactive inequalities. For every nonzero \(v\in\mathcal T_p\),
\[
                       \langle p,v\rangle_L<0 .                       \tag{2}
\]
Indeed the derivative cannot be positive by maximality. If it is zero, \(v\) must be spacelike: a nonzero timelike or null vector has strictly the same sign of Lorentz pairing against all future unit timelike vectors, which is incompatible with the two nonempty active sets. It would then increase the objective by \(t^2\langle v,v\rangle_L>0\) along \(p+t v\). The strict form (2) also proves that \(p\) is a vertex of \(\mathcal N\), since a nonvertex admits a nonzero direction in both signs. The finite check thus consists of examining the vertices of \(\mathcal N\), retaining those attaining \(M\), and testing (1) there. Nonzero feasibility in (1) is a finite collection of linear feasibility tests, by fixing a signed nonzero coordinate to \(+1\) or \(-1\) by positive rescaling.

For the separation formulation, write \(p=\sqrt M\,n\) with \(n\) unit spacelike, and \(v=t n+u\) with \(u\in n^\perp\). Then \(\langle p,v\rangle_L\ge0\) means \(t\ge0\). For \(j\in Z(p)\), its sign constraint is on \(\langle u,x_j\rangle_L\). For \(j\in F(p)\setminus\{i\}\), write \(x_j=n/\sqrt M+\sqrt{1+1/M}\,y_j\) with \(y_j\) its unit orthogonal projection in \(n^\perp\). The inequality from (1) implies \(\langle u,y_j\rangle_L\le0\). When the remaining far set is nonempty, \(u\ne0\) (otherwise \(t\ge0\) and its far sign force \(v=0\)). The two sign sets force \(u\) spacelike in \(n^\perp\), as above; its zero-set hyperplane there is the desired separating hyperplane. Conversely any such separator gives (1) by taking \(t=0\). If the far set is a singleton, \(v=p\) directly works.

## 2. Vertex truncations, sufficiency, and necessity

Fix a vertex \(x_i\) and truncate a sufficiently small corner in any affine projective chart of the polytope, by a level of a linear functional uniquely maximized at that vertex. The cut polytopes \(K_\varepsilon\) preserve all other old vertices, and their new vertices are on its original incident edges \(i\,j\). In hyperboloid coordinates these new vertices are
\[
    z_{ij}=\frac{(1-\theta_j)x_i+\theta_j x_j}{N_{ij}},\qquad
    \theta_j>0,\quad\theta_j\longrightarrow0,\quad
    N_{ij}=\sqrt{1+2\theta_j(1-\theta_j)(\cosh d(x_i,x_j)-1)}>1 .
    \tag{3}
\]
Indeed affine mixing in the projective chart gives positive homogeneous mixing on these two rays. For a fixed cut all the parameters in (3) are strictly between zero and one. The other vertices are unchanged. Any compact proper subbody omitting \(x_i\) is contained in the truncation for sufficiently small cuts, by unique maximization of the cutting functional.

If \(Z(p)=\{i\}\), every new vertex at (3) is strictly between the two strip boundaries for the original maximizing \(p\). The direction \(v=p+x_i\) has \(\langle p,v\rangle_L=M>0\); at any old upper-bound vertex \(j\in F(p)\), its evaluation derivative is \(1-\cosh d(x_i,x_j)<0\), and there are no old lower-bound vertices left. Thus \(p+t v\) is feasible for \(K_\varepsilon\) for small positive \(t\) and improves the objective. If \(i\in F(p)\) and (1) holds, every new vertex at (3) again has strict strip slack, including on an edge to another old farthest vertex, because \(N_{ij}>1\). So \(p+t v\) is feasible for \(K_\varepsilon\) for small positive \(t\). If \(\langle p,v\rangle_L>0\) this improves the objective. If it is zero and there is another far vertex, \(v\) is spacelike by the opposing sign constraints, and the quadratic term improves it. For a sole far vertex take \(v=p\). Both tests therefore strictly lower the width by truncation. If every vertex passes a test, monotonicity of minimal Lassak width, together with the omission of an extreme vertex by any proper convex subbody, proves reducedness.

Conversely, suppose \(i\) passes neither test. If its width dropped under arbitrarily small cuts, choose feasible \(p_\varepsilon\) of strictly greater objective. These poles are uniformly bounded: choose a basis among the old vertex vectors and, if it used \(x_i\), replace that basis vector by one of the cut vertices tending to it. The bounded evaluations on that uniformly nonsingular basis bound the poles. After taking a subsequence, \(p_\varepsilon\to p\in\mathcal N\) with objective at least \(M\), hence \(p\) maximizes. Set \(r_\varepsilon=|p_\varepsilon-p|\) in any Euclidean auxiliary norm, and take a convergent subsequence of the unit displacement vectors to a unit \(v\). The expansion of the strictly improved objective gives \(\langle p,v\rangle_L\ge0\). All original active conditions for \(j\ne i\) hold on \(v\), since those vertices were unchanged.
- If \(i\notin Z(p)\cup F(p)\), the direction lies in \(\mathcal T_p\), contradicting (2).
- If \(i\in F(p)\), the direction satisfies (1), contradicting failure of condition 2.
- If \(i\in Z(p)\), there is another vertex in the supporting face \(K\cap p^\perp\), since condition 1 fails. That face has an edge incident to \(x_i\), with other vertex \(x_j\in Z(p)\); edges of a face are edges of \(K\). The lower cut constraint at \(z_{ij}\), after subtracting the zero evaluations at \(p\) and dividing by \(r_\varepsilon\), gives
\[
  (1-\theta_j)\left\langle\frac{p_\varepsilon-p}{r_\varepsilon},x_i\right\rangle_L
   +\theta_j\left\langle\frac{p_\varepsilon-p}{r_\varepsilon},x_j\right\rangle_L\ge0 .
\]
Passing to the limit gives the missing tangent constraint \(\langle v,x_i\rangle_L\ge0\). Again (2) is contradicted.

Thus a sufficiently small proper corner cut does not lower the width at all, proving non-reducedness and necessity. The strict upper slack from Lorentz normalization is essential; the argument does not assert an analogous Euclidean or spherical criterion.
