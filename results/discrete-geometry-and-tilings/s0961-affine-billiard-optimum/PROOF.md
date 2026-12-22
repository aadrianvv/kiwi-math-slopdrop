# The unique optimal affine position for the shortest Euclidean billiard

Let \(K\subset\mathbb R^d\), \(d\ge2\), be any convex body. Write \(L(K)\) for the minimum length of a closed Euclidean billiard trajectory with the generalized specular reflection rule: one may use a supporting hyperplane at a nonsmooth bounce, but not arbitrary-angle wave diffraction. Equivalently, by [Bezdek–Bezdek, Geom. Dedicata 141 (2009), Lemmas 2.3–2.4](https://arxiv.org/pdf/1110.4324#page=7), \(L(K)\) is the least perimeter of a closed polygon (two-sided backtracking segments allowed) that cannot be translated into \(\operatorname{int}K\). That minimum is attained by at most \(d+1\) sides.

**Theorem.** There is a unique maximizing placement of \(K\), up to Euclidean motions, for the functional \(A\mapsto L(AK)\) over all \(|\det A|=1\). More precisely, there is a unique matrix \(Q_*=(A^TA)^{-1}\) for the maximizing maps. It has an exact contact characterization using at most \(d(d+1)/2\) explicitly defined positive semidefinite matrices. All of this holds for nonsymmetric and nonsmooth bodies. For polytopes the placement and value are given by a finite convex program with semidefinite constraints. In particular the regular simplex uniquely maximizes \(L\) among equal-volume \(d\)-simplices, yielding the sharp upper bound on the Dirichlet heat-trace exponent within that class by [the simplex heat-trace theorem](../../analysis-probability-and-optimization/s0137-mardby-rowlett-sharp-dirichlet-heat-trace/PROOF.md).

## 1. A dual formula for the length

Place \(0\) in the interior of \(K\), and let \(h_K\) be its support function. For any nonempty compact convex set \(H\), let \(r_K(H)\) be the infimum of \(\lambda\ge0\) such that \(H\subset a+\lambda K\) for some \(a\). Equivalently,
\[
 r_K(H)=\min_{a\in\mathbb R^d}\max_{n\in S^{d-1}}\frac{h_H(n)-a\cdot n}{h_K(n)}. \tag{1}
\]
The inner maximum is always nonnegative (test \(n,-n\)); it is continuous in \(a\) and coercive, by testing \(n=-a/|a|\). At a minimizing \(a\), zero belongs to the convex hull of the vectors \(n/h_K(n)\) from the maximizing directions. Otherwise strict separation of their compact convex hull from zero gives \(v\) with \(v\cdot n/h_K(n)>0\) uniformly there. The same holds in an open neighborhood of these directions; compactness bounds the objective uniformly below the maximum outside that neighborhood. Thus moving \(a\) slightly in direction \(v\) contradicts minimality. Carathéodory gives at most \(d+1\) directions and weights \(\theta_i\ge0\), \(\sum\theta_i=1\), with \(\sum_i \theta_i n_i/h_K(n_i)=0\). Taking \(w_i=\theta_i n_i/h_K(n_i)\) and padding by zeros yields
\[
 r_K(H)=\max_{\mathcal W_K}\sum_{i=1}^{d+1} h_H(w_i),\qquad
 \mathcal W_K=\left\{(w_i)_{1}^{d+1}:\sum_i w_i=0,\quad\sum_i h_K(w_i)=1\right\}.
 \tag{2}
\]
The inequality for every such tuple follows by summing \(h_H(w_i)\le a\cdot w_i+\lambda h_K(w_i)\); the chosen maximizing directions attain equality in (1). The tuple set is compact: if \(rB\subset K\), \(h_K(w_i)\ge r|w_i|\). Translation of \(K\) does not change its normalization, by balance.

For a tuple \(w\in\mathcal W_K\), define \(s_i=\sum_{j=1}^i w_j\), including \(s_{d+1}=0\). If \(U\) is a linear map and \(R(U s)\) denotes the radius of the least enclosing Euclidean ball of the points \(U s_i\), then
\[
 L(AK)^{-1}=\max_{w\in\mathcal W_K}R(A^{-T}s). \tag{3}
\]
To prove this, strict translatability of a compact hull \(H\) into \(K\) is equivalent to \(r_K(H)<1\): interior inclusion gives uniform positive slack and then a slightly smaller homothetic fit. The reciprocal of \(L(AK)\) is therefore the maximum of \(r_{AK}(H)\) over hulls of loops of length at most one, since one can shrink or enlarge a loop at fixed \(r\)-to-length ratio. One may use all rectifiable loops: select at most \(d+1\) ordered points maximizing the supports in (2) and join them, preserving failure to translate and decreasing length. The formula \(r_{AK}(H)=r_K(A^{-1}H)\) changes \(w_i\) to \(A^{-T}w_i\) in (2).

For a loop of length at most one, choose one maximizing point for each of those support directions and reorder the tuple by visiting times along the loop, permissible since \(\mathcal W_K\) is closed under permutations. With these points \(x_i\) and cyclic edges \(u_i=x_{i+1}-x_i\), summation by parts gives \(\sum_i (A^{-T}w_i)\cdot x_i=-\sum_i (A^{-T}s_i)\cdot u_i\). Subtracting any common center does not affect the sum, since \(\sum_i u_i=0\), and \(\sum_i|u_i|\le1\). The least enclosing ball gives the upper bound in (3). Conversely for a tuple choose its least-ball center \(c\) and write it as a convex combination with weights \(\theta_i\) of the points \(A^{-T}s_i\) on the sphere. Such a combination exists by the same separating-direction argument (a small displacement decreases all active distances and preserves the slack at the others). Put \(u_i=-\theta_i(A^{-T}s_i-c)/R(A^{-T}s)\). They close, their total length is one, and \(-\sum_i (A^{-T}s_i)\cdot u_i=R(A^{-T}s)\). The resulting polygon hull's true supportive sum is at least the prescribed values at its ordered vertices. This proves (3), including existence of a maximizing length-one loop. The radius is nonzero because the tuple cannot be all zero and \(A\) is invertible.

## 2. Convex position and its contact characterization

Let \(\mathcal C_K\) be the compact set of matrices
\[
 C=\sum_i\theta_i s_i s_i^T-\bar s\bar s^T,\qquad
 \bar s=\sum_i\theta_i s_i,\quad
 w\in\mathcal W_K,\quad \theta_i\ge0,\quad\sum_i\theta_i=1.
 \tag{4}
\]
They are positive semidefinite. For \(Q=(A^TA)^{-1}\), (3) gives
\[
 L(AK)^{-2}=\Phi_K(Q):=\max_{C\in\mathcal C_K}\operatorname{tr}(QC). \tag{5}
\]
Indeed every variance in (4) with the \(Q\)-inner product is at most the squared least radius: subtracting any common center splits the mean square into variance plus a nonnegative center displacement. Conversely the weights from a least-ball center as in §1 give variance exactly the squared radius. Thus \(\Phi_K\) is a continuous, positively homogeneous, convex function on the real symmetric matrices.

To maximize \(L\) fix \(\det Q=1\); equivalently minimize (5) over positive definite \(Q\) with \(\det Q\ge1\), as scaling a matrix of larger determinant down strictly decreases \(\Phi_K\). For any unit vector \(v\) the antipodal pair \(w=v/(h_K(v)+h_K(-v))\), \(-w\), with zeros padded, yields radius squared \(v^TQv/[4(h_K(v)+h_K(-v))^2]\). Hence \(\Phi_K(Q)\ge\lambda_{\max}(Q)/(4\operatorname{diam}(K)^2)\). In any minimizing sublevel set the largest eigenvalue is bounded and, by the determinant constraint, the smallest eigenvalue is bounded away from zero. Compactness gives existence. Two distinct minimizing determinant-one matrices would have a midpoint with determinant strictly greater than one by strict concavity of \(\log\det\); taking the midpoint and scaling down would strictly improve the value. Thus \(Q_*\) is unique, and all realizing maps differ by an orthogonal factor on the left.

The exact contact criterion for a determinant-one candidate \(Q\) is
\[
 \sum_{j=1}^k a_j C_j = \frac{\Phi_K(Q)}{d} Q^{-1},\qquad
 C_j\in\mathcal C_K,\quad\operatorname{tr}(QC_j)=\Phi_K(Q),\quad
 a_j\ge0,\quad\sum_j a_j=1,\quad k\le d(d+1)/2 .
 \tag{6}
\]
For necessity consider any tangent matrix \(D\) with \(\operatorname{tr}(Q^{-1}D)=0\). The path \(Q+\varepsilon D\), rescaled to determinant one, has derivative \(D\) at zero. The directional right derivative of the support function (5) is the maximum \(\operatorname{tr}(DC)\) over its active matrices. The identity follows by using any active matrix for the lower estimate and a convergent subsequence of near-direction maximizers for the upper estimate; normalization gives only \(O(\varepsilon^2)\) error by the local Lipschitz bound. Since the tangent derivative is nonnegative for every such \(D\), separation implies the orthogonal projection of the convex hull of the active matrices onto this tangent hyperplane contains zero. Hence their convex hull contains a multiple of \(Q^{-1}\). Testing against \(Q\) fixes the multiple as in (6). The active set lies in the single affine hyperplane \(\operatorname{tr}(QC)=\Phi_K(Q)\); its dimension is at most \(d(d+1)/2-1\), giving precisely the stated contact bound by Carathéodory. Conversely (6) gives, for every \(Q'>0\) with \(\det Q'\ge1\),
\[
 \Phi_K(Q')\ge\frac{\Phi_K(Q)}d\operatorname{tr}(Q^{-1/2}Q'Q^{-1/2})
       \ \ge\ \Phi_K(Q),
\]
by the arithmetic–geometric mean inequality, with equality for determinant-one matrices only at \(Q'=Q\).

## 3. Finite polytope program and examples

If \(K=\{x:n_i\cdot x\le b_i,\ 1\le i\le M\}\) is a polytope with \(0\) inside, (1) can be restricted to the facet inequalities, since these completely test inclusion in \(a+\lambda K\). Its finite dual maximizes \(\sum_i\lambda_i h_H(n_i)\) over \(\lambda_i\ge0\), \(\sum_i\lambda_i n_i=0\), \(\sum_i\lambda_i b_i=1\), by the same argument. A maximum is attained at a vertex of this compact feasible polytope, and each vertex has at most \(d+1\) nonzero entries: if the corresponding columns \((n_i,b_i)\) are dependent, a small perturbation in both signs preserving the equalities would contradict extremality. Thus in (3) one needs only the finitely many extreme weight vectors and permutations of their vectors \(\lambda_i n_i\). They depend on \(K\) alone and can be enumerated by independent column sets and solving linear systems, without testing regularity or actual incidence of prospective billiard paths. For each resulting partial-sum configuration \(S=\{s_i\}\), its squared \(Q\)-radius is at most \(t\) iff there exist a vector \(z_S\) and scalar \(b_S\) with
\[
 s_i^TQ s_i-2z_S\cdot s_i+b_S\le t\quad(i\in S),\qquad
 \begin{pmatrix} Q&z_S\\ z_S^T&b_S\end{pmatrix}\succeq0 .
 \tag{7}
\]
This is the least enclosing ball constraint after substituting \(z_S=Qc\) and using the Schur complement \(b_S\ge c^TQc\). Minimize \(t\) subject to (7) for each configuration and \(\log\det Q\ge0\), \(Q>0\), a finite convex program. This is not a claim of polynomial-time complexity in unrestricted dimension.

For centrally symmetric \(K\), this recovers the classical John position: \(L(K)=4r_{\mathrm{in}}\) when its center is zero. Every loop of length \(\ell\) fits a radius-\(\ell/4\) ball (center at the midpoint of two arclength-antipodal points, by the triangle inequality on either half). If \(h_K(n)=r_{\mathrm{in}}\), the antipodal points \(\pm r_{\mathrm{in}}n\) on the inscribed ball are on the two supporting hyperplanes, giving a shortest two-bounce. Maximizing this inradius over volume-preserving maps is precisely making the unique largest inscribed ellipsoid round. No new centered John theorem is asserted.

For a regular simplex the orthogonal symmetry group acts irreducibly on \(\mathbb R^d\); uniqueness of \(Q_*\) forces it to commute with this group and hence to be a scalar (an eigenspace would be invariant), so \(Q_*=I\). Since all equal-volume simplices are affinely equivalent with determinant of absolute value one, this proves the regular simplex's unique maximality. For its explicit value, put \(N=d+1\) and let \(F\) be its common facet area. Use the unnormalized vectors \(F n_i\), so the squared distances between two partial sums at cyclic lag \(j\) are \(F^2 j(N-j)/d\), by \(\langle n_i,n_k\rangle=-1/d\) for \(i\ne k\). Their cyclic shift is a Euclidean congruence, so their barycenter is the least enclosing ball center (all centered lengths equal, and moving away raises the average squared distance). The squared radius is \(F^2(d+2)/12\) by averaging the pairwise squares. The simplex normalization in (2) divides these vectors by \(dV\), which follows from \(\sum_i F n_i=0\) and \(\sum_i F h_K(n_i)=dV\); this is the only nonnegative normalized dependence among its fixed facet normals. Thus \(L=h\sqrt{12/(d+2)}\) where \(h=dV/F\) is the altitude, or \(L=a\sqrt{6(d+1)/(d(d+2))}\) at side length \(a\).

**Scope and priority.** The classical nontranslatability theorem is Bezdek–Bezdek's as cited above, and [Akopyan–Balitskiy–Karasev–Sharipova, Theorem 2.1](https://arxiv.org/pdf/1401.0442#page=3) gives the corresponding formulation even in asymmetric norms. [Artstein-Avidan–Karasev–Ostrover](https://www.math.tau.ac.il/~ostrover/Research/VM.pdf) connect related Minkowski lengths to symplectic capacities of Lagrangian products; no general symplectic-capacity extremum is asserted here. [Rudolf–Krupp 2022, §5 and Proposition 7](https://doi.org/10.1007/s10711-022-00717-3) already use the balanced polygon of successive normals scaled onto a sphere in their algorithm for shortest **regular** paths. Equations (2)–(5) include partial configurations with inactive sphere points and apply to every generalized shortest path via the hull duality. [Bédaride–Rao 2014](https://arxiv.org/abs/1112.2370) give the regular simplex's one-bounce-per-face periodic orbit by explicit coordinates; the displayed regular radius calculation is compatible with that known orbit, not a claim to discover it. The distinct assertion is the optimizing affine placement with uniqueness and contact certificates, not the previously known billiard reflection or finite-bounce condition. No matching general placement result was found in the targeted search.
