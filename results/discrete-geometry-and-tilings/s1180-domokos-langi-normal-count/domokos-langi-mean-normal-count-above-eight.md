# Domokos–Lángi Question 1: a convex hexagon with mean normal count $97/12$

Research proof, 19 December 2026.

**Theorem.** The hexagon
\[
 P=\operatorname{conv}\bigl((0,0),(3,0),(4,1),(3,3),(1,4),(0,3)\bigr)
\]
has $n(P)=97/12>8$, with normals counted by their boundary starting points. More generally, for every $d\ge2$ the polytope $P\times[-1,1]^{d-2}$ has
\[
 n\bigl(P\times[-1,1]^{d-2}\bigr)=\frac{109}{12}3^{d-2}-1>3^d-1.
\]
There are even real-analytic positive-curvature convex bodies with $n(K)>3^d-1$ in every $d\ge2$.

This answers the literal planar existence question of [Domokos–Lángi 2014, §4, Question 1, pp. 11–12](https://arxiv.org/pdf/1406.0813#page=11), also in their [revised manuscript](https://real.mtak.hu/16578/1/DomokosLangi_revised.pdf#page=11). Their introduction traces the broader extremal problem to Santaló in 1944. The value of the unrestricted supremum is not asserted. The upper bound $3^d-1$ for *centrally symmetric* bodies of Hann and Hug remains untouched. This is the volume mean, not the boundary mean compared against it in Domokos–Lángi's separate Conjecture 1; [Talia's 2026 counterexample to that conjecture](https://projectdiderot.com/papers/2e260fde-825f-44c5-a2eb-5c6e63b84611) has volume mean tending to $6.4$. Targeted searches for Question 1 and later examples above $8$ did not find an earlier resolution.

## 1. The planar count reduces to three areas

For a polygon $Q$ and edge $e=[a,b]$, let $S_e$ be the strip whose perpendicular projection onto the edge's line is in $e$. Its boundary consists of the two perpendiculars at $a,b$. At a point $p$ in the polygon interior outside all these strip-seam lines, the local minima of squared distance on $\partial Q$ are exactly the relative-interior projections on the edges. At a vertex $v$, the vector $p-v$ lies in the cone of the two incident edge rays from $v$ and has strictly positive dot product with at least one such ray, since its squared length is the dot product with a nonnegative linear combination of the rays. Thus a vertex is never a local minimum. A vertex is a local maximum precisely when $v-p$ has strictly negative dot product with both rays, i.e. is in the open outward normal cone. Once seam lines are removed, the polygonal squared distance has only these strict extrema; its strict local maxima and minima alternate around the boundary. All other normals through $p$ are excluded by the same edge-foot or vertex-cone tests. Thus (also the planar case of the face-wedge Euler identity noted by Domokos–Lángi)
\[
 n(Q)=\frac{2}{|Q|}\sum_{e\subset\partial Q}|Q\cap S_e|.                     \tag{1}
\]

Label the listed vertices $A,B,C,D,E,F$ in that order. Each oriented side strictly supports all the other vertices on its left, so these are their cyclic edges. The shoelace sum is $24$ and $|P|=12$. Swapping the two coordinates exchanges $A B$ with $F A$, $B C$ with $E F$, and $C D$ with $D E$. The three representative clipped areas are:
* $AB$: the strip is $0\le x\le3$, removing just the triangle $BCD$ of area $3/2$. The remaining area is $21/2$.
* $BC$: the strip is $3\le x+y\le5$, removing triangles $ABF$ and $CDE$ of respective areas $9/2$ and $3/2$. The remaining area is $6$.
* $CD$: with $\ell=-x+2y$ the strip is $-2\le\ell\le3$. The far sides remove the triangle with vertices $(2,0),B,C$ of area $1/2$ and the quadrilateral with vertices $D,E,F,(0,3/2)$ of area $15/4$. The remaining area is $31/4$.

Hence the sum of all six clipped areas is $2(21/2+6+31/4)=97/2$ and (1) gives $97/12$.

## 2. Products

For a convex body $Q$, let $N_Q(x)$ be its outward normal cone, with $N_Q(x)=\{0\}$ at an interior point. For an interior target $p$, each normal is determined by its base $x\ne p$ satisfying $x-p\in N_Q(x)$. Since $N_{Q\times R}(x,y)=N_Q(x)\times N_R(y)$, allowing the additional zero-displacement base $p$ in each body gives
\[
 n(Q\times R,(p,q))+1=(n(Q,p)+1)(n(R,q)+1).
\]
Integrating over independent uniform coordinates proves the claimed formula because an interval has two normals through each interior point. The strict comparison is $109/12>9$. Taking $\lfloor d/2\rfloor$ copies of the hexagon, with one interval if $d$ is odd, gives the stronger value $n+1=(109/12)^{\lfloor d/2\rfloor}3^{d\bmod 2}$. These products are also simple polytopes, so the analytic smoothing below applies to them.

## 3. Analytic positive-curvature witnesses

Here is a smoothing argument in every dimension that keeps the relevant multiplicities, not a continuity assumption for arbitrary Hausdorff approximation. Let $Q=P\times[-1,1]^{d-2}$, a **simple** polytope, and write its facet inequalities as $u_i\cdot x-b_i\le0$, with outward unit normals $u_i$. For $\epsilon>0$ small put
\[
 Q_\epsilon=\left\{x:\ \sum_i e^{(u_i\cdot x-b_i)/\epsilon}\le1\right\}.
\]
It is contained in $Q$ and eventually contains every compact subset of $\operatorname{int}Q$, so it converges to $Q$ in Hausdorff distance and volume. The defining function has everywhere positive definite Hessian since the facet normals span $\mathbb R^d$. For small $\epsilon$ an interior point has function value less than one, so the level one has nonzero gradient. Thus its boundary is analytic and positively curved.

Ignore the null set of $p$ for which a normal through $p$ is based at some $x\in\operatorname{relint}F$ with $x-p$ on the relative boundary of $N_Q(F)$: for a face of codimension $r$ the exceptional set is contained in $F-\partial_{\rm rel}N_Q(F)$, a finite union of sets of dimension at most $d-1$. Fix another interior $p$, and any of its finitely many normals based at $x\in\operatorname{relint}F$. Simplicity gives exactly $r$ active normals $u_1,\dots,u_r$, independent in the orthogonal complement $E$ of the face direction space $T$. Write $x-p=\sum_{i=1}^r \gamma_i u_i$ with $\gamma_i>0$.

Look for a new normal base $X=x+\epsilon a+y$, with $a\in E,\ y\in T$. The level equation and normal equation (using the gradient multiplied by $\epsilon$) are
\[
 \sum_i e^{(u_i\cdot X-b_i)/\epsilon}=1,\qquad
 \sum_i e^{(u_i\cdot X-b_i)/\epsilon}u_i=\lambda(X-p).
\]
The inactive terms tend to zero in $C^1$ in the unknowns near each point with $y=0$ and bounded $a,\lambda$, since they have a strict unscaled slack uniformly on a small neighborhood. With only the active terms and $\epsilon=0$ the equations have a solution $y=0$, $\lambda=(\sum_i\gamma_i)^{-1}$ and $e^{u_i\cdot a}=\lambda\gamma_i$. The derivative in $(a,y,\lambda)$ is nonsingular: its homogeneous kernel has $\delta y=0$ from projection onto $T$, while the $E$ equation gives $e^{u_i\cdot a}\langle u_i,\delta a\rangle=\gamma_i\delta\lambda$ for each $i$. The scalar equation then gives $\delta\lambda\sum_i\gamma_i=0$, forcing all increments to vanish. The perturbed equations consequently have a solution by the local implicit-function theorem (or its stability under small $C^1$ perturbations). It has $\lambda>0$ and base $X\to x$. For the finitely many bases at the fixed $p$, choose disjoint neighborhoods to keep these normals distinct.

Thus for a.e. $p\in Q$, $\liminf_{\epsilon\downarrow0} n(Q_\epsilon,p)\ge n(Q,p)$ (define the count to be zero outside the approximating body). Fatou and volume convergence give $\liminf_{\epsilon\downarrow0}n(Q_\epsilon)\ge n(Q)>3^d-1$.