# Every sequence of Steiner symmetrals of compact sets converges in shape

Research draft, 17 December 2026. Solution of [Bianchi–Burchard–Gronchi–Volčič, Open Problem 6.2](https://arxiv.org/pdf/1206.2041#page=11) in all dimensions for arbitrary nonempty compact sets. [Jacopo Ulivelli, arXiv:2611.21167, Theorem 1.1](https://arxiv.org/pdf/2611.21167#page=2), already proves the convex-body case including universal rotations with square-summable successive increments; his separate arbitrary compact-set extension concerns **Minkowski**, not Steiner, symmetrization. The new scope here is Steiner on arbitrary compact sets, including nonconvex and null-volume sets. The support function of a compact set sees only its convex hull, so does not prove this extension. Here parallel-set polynomial moments suffice.

**Theorem.** For any directions \(u_1,u_2,\ldots\) in \(\mathbb R^d\) there are rotations \(R_n\in SO(d)\), depending only on the directions, such that for **every** nonempty compact \(K\), \(R_n S_{u_n}\cdots S_{u_1}K\) converges in Hausdorff distance and in symmetric difference to a compact set of the original volume. The rotations can be chosen with \(\sum_n d_{SO(d)}(R_{n+1},R_n)^2<\infty\). If some unrotated orbit fails to converge, every common correcting sequence with this property necessarily has nonsummable successive distances. In fact any two Hausdorff cluster points of any finite tuple of unrotated orbits belong to the same simultaneous orthogonal (even rotational) orbit. No assertion of literal convergence without rotations or of a general quantitative rate is made.

## 1. Offset bookkeeping

We use the compact-set convention that each nonempty fibre is replaced by the centered closed interval of its length, even when that length is zero. Steiner preserves compactness, Lebesgue volume and inclusion in a centered ball. For example, compactness follows by upper semicontinuity of length on the compact projection: along \(y_i\to y\), the sections of a fixed compact set eventually lie in any prescribed neighborhood of its limiting fibre at \(y\), by compactness. The volume statement is Fubini. The inclusion into a centered ball follows by comparing fibres with that ball's. Write \(K_n=S_{u_n}K_{n-1}\) and \(A_n=K_n+B_\delta\) for a fixed \(\delta>0\). For nonempty compact fibres the interval of the sum of their lengths is included in the Steiner rearrangement of the fibre of the Minkowski sum at the summed base point, by the one-dimensional Brunn–Minkowski inequality. The length-zero cases also follow from a single translate. Consequently
\[
 A_n\subset S_{u_n}A_{n-1},\qquad
 e_n:=\mathcal E(A_{n-1})-\mathcal E(A_n)\ge0,\qquad
 \mathcal E(A)=\int_A(1+|x|^2)\,dx .
\tag{1}
\]
Here centering the intervals lowers the second moment and all sets are bounded by a fixed centered ball. Thus \(\sum_n e_n<\infty\), and \(e_n\) bounds both the second-moment drop from \(A_{n-1}\) to its symmetral and the lost volume from that symmetral to \(A_n\).

We also use that Hausdorff convergence of nonempty compact sets in a bounded ball implies indicator convergence in \(L^1\) for each fixed positive offset. This is [Bianchi et al., Lemma 3.1(i)](https://arxiv.org/pdf/1206.2041#page=5). Directly, Hausdorff closeness \(\eta\) sandwiches the offsets between offsets of the limit with radii \(\delta-\eta,\delta+\eta\). For any compact set \(P\), its parallel volume \(V(t)\) satisfies \(V(t)\le (t/r)^d V(r)\) for \(t\ge r>0\): for finite \(P\), contract each Voronoi cell radially about its site, then take finite nets for compact \(P\). Thus the sandwich shell volume tends to zero. Every positive offset is the closure of its interior, by approaching a point at distance \(\delta\) along a segment toward its nearest point. Two such regular-closed sets equal almost everywhere are equal as sets.

## 2. Polynomial moments average with a summable error

Let \(\mathcal P_p\) be the real polynomials of degree at most \(p\), made into an orthogonal \(O(d)\)-representation by the inner product integrating their products over the unit ball. Use the dual orthogonal representation \(\rho_p\), and write \(v_p(A)\) for the vector (linear functional) \(q\mapsto\int_A q\). Thus \(v_p(RA)=\rho_p(R)v_p(A)\). For the reflection \(r_u\) in \(u^\perp\), we claim
\[
 v_p(A_n)=\tfrac12\bigl(I+\rho_p(r_{u_n})\bigr)v_p(A_{n-1})+\varepsilon_n,
 \qquad \|\varepsilon_n\|\le C_{p,R,\delta} e_n.
\tag{2}
\]

To see this uniformly for norm-one test polynomials \(q\), take coordinates \((y,t)\) with \(t\) along \(u_n\). Replacing \(q\) by its even part in \(t\) does not change the integral on the symmetral. That even part is a polynomial in \((y,t^2)\); on the fixed bounding region it is Lipschitz in \(t^2\), uniformly in \(q\) and the direction, by finite dimensionality and orthogonality of rotations. On a fibre \(E\), write \(I\) for its centered interval and pair equal masses \(E\setminus I\) and \(I\setminus E\) using any coupling of their restricted Lebesgue measures; explicitly take their product measure divided by the common mass, or zero if that mass vanishes. Every paired exterior/interior pair satisfies \(t_{\rm out}^2\ge t_{\rm in}^2\). The absolute change of the even polynomial integral is bounded by its Lipschitz constant times
\[
 \int (t_{\rm out}^2-t_{\rm in}^2)\,d\pi
 =\int_E t^2\,dt-\int_I t^2\,dt .
\]
This proves the summable estimate for \(v_p(S_u A_{n-1})\) minus the reflection average of \(v_p(A_{n-1})\), after integrating fibres; the perpendicular part of the radial second moment cancels. The inclusion error from \(S_u A_{n-1}\) to \(A_n\) is bounded by the uniform sup norm of \(q\) times the lost volume. These are the two drops charged in (1), proving (2).

The same statement holds for any finite direct sum of these moment vectors, allowing finitely many initial compacts and finitely many positive offset radii. The \(O(d)\) action on that direct sum is simultaneous; a common Steiner direction uses the same reflection on every summand. The error norms still sum to a finite value, since the individual Lyapunov budgets do.

## 3. The orbit convex hull is an asymptotic invariant

For any vector \(x\) in such a finite orthogonal direct sum and test vector \(y\), set
\[
                  H_y(x)=\max_{g\in O(d)}\langle \rho(g)x,y\rangle .
\]
This is the support function of the orbit convex hull at \(y\), viewed as a function of \(x\). It is convex in \(x\), invariant under the group, and \(\|y\|\)-Lipschitz. Thus the recurrence (2) gives
\[
 H_y(x_n)\le H_y(x_{n-1})+\|y\|\|\varepsilon_n\|.
\]
Each such real sequence converges: adding the tail of this summable error makes it nonincreasing and bounded below. In particular any two cluster vectors have exactly the same support function, hence the same orbit convex hull.

For an orthogonal compact group, equality of orbit convex hulls implies equality of orbits. Their common maximal Euclidean norm is the norm of either orbit. Each first-orbit point is then a convex combination of second-orbit points of that same norm, and strict convexity of the Euclidean ball forces all the positively used points to coincide with it (the zero-norm case is trivial). The convex hulls here are compact in finite dimension.

Let \((L_i)_i,(L'_i)_i\) be two Hausdorff cluster tuples of the orbits of a finite list \((K_i)_i\). Simultaneously use all moments of degree at most \(p\) on radii \(2^{-1},\ldots,2^{-p}\) for every coordinate of the tuple. By offset continuity these limit moments are cluster vectors in the preceding argument, so some \(g\in O(d)\) matches them all. For increasing \(p\) the sets of matching \(g\)'s form nested nonempty closed subsets of \(O(d)\). A single \(g\) therefore matches all offsets in this countable list and all polynomial integrals. Polynomials are dense in the continuous functions on the bounding ball, so these equalities identify the two offset indicators almost everywhere. Regular closedness identifies the offsets as sets; intersecting as the radii decrease to zero gives \(gL_i=L'_i\) simultaneously. This proves the joint orbit statement.

## 4. Square-summable lifts for each finite tuple

In the recurrence (2) write \(P_n=(I+\rho(r_{u_n}))/2\), an orthogonal projection. The moment sequence is bounded, and \(\sum_n\|\varepsilon_n\|<\infty\). Consequently
\[
 \|x_{n-1}-P_nx_{n-1}\|^2
 =\|x_{n-1}\|^2-\|P_nx_{n-1}\|^2
 \le\|x_{n-1}\|^2-\|x_n\|^2+C\|\varepsilon_n\|.
\]
Sum this telescope and add the square-summable errors to conclude
\[
                  \sum_n\|x_n-x_{n-1}\|^2<\infty. \tag{3}
\]
This holds for each finite direct sum of compact offset moments.

Fix a finite compact source tuple and one Hausdorff cluster tuple \(\mathbf L\). It has a common reflection symmetry: pass to a further subsequence on which the last directions \(u_n\) converge and use the exact last-reflection symmetry of every iterate and continuity of rotation/reflection in the Hausdorff metric. The same is true of every tuple cluster. Thus their simultaneous \(O(d)\) orbit is also their \(SO(d)\) orbit, using a common reflection on the input side if necessary.

Among the finite systems of tests in §3, take one for which the stabilizer in \(SO(d)\) of the moment vector \(x_*\) of \(\mathbf L\) equals the actual tuple stabilizer. Such a system exists: the test-system stabilizers are descending closed Lie subgroups of \(SO(d)\) with intersection the actual tuple stabilizer by offset moment identification. In any descending chain of closed subgroups of a compact Lie group, the dimensions eventually stabilize; from that time their identity components agree, and then the finite numbers of components eventually stabilize as well. So the chain terminates. Use the corresponding finite vector sequence \(x_n\) of the current compact tuple, with (3).

The smooth compact embedded orbit \(\mathcal O=SO(d)x_*\) is a homogeneous manifold in this finite-dimensional orthogonal representation. By §3 and precompactness the distance from \(x_n\) to \(\mathcal O\) tends to zero. For late n, let \(\widehat x_n\) be its nearest point in the orbit. The nearest-point projection is Lipschitz in a sufficiently small tube of a smooth compact embedded manifold (local smooth tubular projection with uniform bounds), so (3) gives \(\sum_n\|\widehat x_{n+1}-\widehat x_n\|^2<\infty\). Lift these orbit points to \(Q_n\in SO(d)\) with \(Q_n x_*=\widehat x_n\) and square-summable increments, by choosing successive small lifts. More explicitly, the orbit map at the identity has a smooth local section around \(x_*\) carrying \(x_*\) to the identity (invert the exponential on a complement of the stabilizer Lie algebra in its orbit chart). Given \(Q_n\), apply this section to \(Q_n^{-1}\widehat x_{n+1}\). This gives \(Q_{n+1}=Q_n h_n\) with \(d(h_n,1)\le C\|\widehat x_{n+1}-\widehat x_n\|\), by orthogonality of the representation and the smooth section. Finite initial choices are immaterial. These are the local orbit lifts of Ulivelli's §3, now applied to summably perturbed compact-offset moments.

Set \(R_n=Q_n^{-1}\). Then \(R_n x_n\to x_*\), with square-summable rotation steps. Each Hausdorff cluster of the entire corrected tuple is some \(g\mathbf L\) by §3 and precompactness of \(SO(d)\). Its moment vector in the chosen tests is \(x_*\), so \(g\) fixes \(x_*\), hence the entire tuple. Thus \(R_n\) aligns the full compact tuple to \(\mathbf L\), not only its truncated moments.

## 5. One square-summable rotation sequence for all initial sets

Apply [Ulivelli's minimal-stabilizer argument, Proposition 3.5](https://arxiv.org/pdf/2611.21167#page=10), now using the compact-set joint shape and square-summable lift proved above. Among stabilizers in \(SO(d)\) of all cluster points of all finite tuples of compact orbits, choose one minimal by inclusion, possible by the descending-chain property. Choose a witnessing tuple and a cluster point \(\mathbf L\) with that stabilizer G. Fix the rotations from §4 aligning this tuple to \(\mathbf L\).

For an arbitrary further compact K, along the original uncorrected subsequence tending to \(\mathbf L\) take a further subsequence on which \(K_n\to L\). By minimality the stabilizer of \((\mathbf L,L)\) is \(G\cap\operatorname{Stab}(L)=G\). Now take any cluster point of \(R_n K_n\); refine its subsequence so that the uncorrected enlarged tuple tends to \((A,B)\) and the rotations tend to R. The joint orbit result in §3 gives \((A,B)=Q(\mathbf L,L)\) for some rotation Q. Since \(RA=\mathbf L\), \(RQ\in G\), so \(RB=RQL=L\). Thus every corrected cluster point is L and the same rotations work for all initial sets. If \(\sum_n d(R_{n+1},R_n)<\infty\), the rotations converge by completeness; then convergence of each corrected orbit would imply convergence of each original orbit. This proves the claimed nonsummability in the nontrivial case. The identity rotations suffice if every original orbit converges.

Finally volume preservation and Hausdorff outer containment imply \(|K|\le|L|\). Conversely, offset continuity and offset monotonicity from (1), unaffected by rotations, give \(|L^\delta|\le|K^\delta|\) for every δ>0, hence \(|L|\le|K|\) by decreasing the offset to zero. Hausdorff outer containment bounds the excess volume outside L by \(|L^\eta\setminus L|\) when the Hausdorff error is at most \(\eta\). This tends to zero, and the equal volumes give symmetric-difference convergence, including the null-volume case.
