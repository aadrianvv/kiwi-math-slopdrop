# A constructive smooth, strictly convex Minkowski-indecomposable body

Research draft, not externally refereed.

**Theorem.** For every \(d\ge3\) there is an explicit \(\alpha_d>0\) and a deterministic construction of a full-dimensional Minkowski-indecomposable body \(K\subset\mathbb R^d\), with the origin in its interior, for which both \(h_K\) and \(h_{K^\circ}\) are \(C^{1,\alpha_d}\) on the sphere. In particular \(K\) and \(K^\circ\) are strictly convex, and both their boundaries are \(C^{1,\alpha_d}\). The construction can be started at the unit ball, or arbitrarily close in Hausdorff distance to any specified body containing the origin in its interior (after translating the starting body if needed). From explicitly computable initial data such as the ball it produces rational polytopes converging to \(K\) with a prescribed Hausdorff error bound, without any oracle choosing a point in a residual set.

[Goodey, *Open Problem Session*, Banach Center Publ. 84 (2009), no. 3, pp. 217–218](https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=1) records that smooth, strictly convex, indecomposable bodies exist by the intersection of two dense \(G_\delta\) sets and asks for concrete examples. This is not a new qualitative existence argument. The added points are a deterministic construction from rational meshes and uniform positive Hölder regularity on both sides of polarity. [Schneider (2014), p. 166](https://doi.org/10.1017/CBO9781139003858), also quoted by [Lahr–Niemeyer (2025), footnote 23](https://arxiv.org/pdf/2412.00649v2#page=22), records the lack of concrete examples. We use “smooth” in the original sense of a unique supporting hyperplane at each boundary point, not \(C^\infty\). [Sallee's local rolling-ball obstruction](https://doi.org/10.1007/BF02790753), discussed in Schneider's notes to §3.2, indicates why the construction does not seek a uniformly positively curved limit.

## 1. A well-conditioned simplicial near approximation

For a convex body \(L\), let \(h_L\) be its support function, and write \(X_L(u)=h_L(u)u+\nabla_S h_L(u)\) when the latter is differentiable. If \(H\) is a fixed \(C^\infty\) positive-curvature body with \(0\in\operatorname{int}H\), then the eigenvalues of \(Q_{h_H}=\nabla_S^2 h_H+h_H I\) lie between positive numbers \(\ell,L\). In particular \(\ell B^d\) is a Minkowski summand. The maps \(X_H\) are Lipschitz, and for \(u_i,u_j\) on the sphere
\[
 (X_H(u_i)-X_H(u_j))\cdot u_i\ge \ell(1-u_i\cdot u_j).
 \tag{1}
\]
This follows by separating the ball summand and applying the supporting inequality to the other summand. Constants denoted \(c_H,C_H\) below may depend on \(d\), inner and outer radius bounds of \(H\), and \(\ell,L\), but not on the mesh size.

Choose a separated \(s\)-net \(u_1,\ldots,u_N\) on \(S^{d-1}\), with separation and covering radii bounded by constant multiples of \(s\) in the indicated directions, and \(N\le C_d s^{-(d-1)}\). Take \(x_i=X_H(u_i)\) and choose \(y_i\) within \(c_Hs^2\) of \(x_i\) as follows. Put
\[
 D_0=(d-1)^2,\qquad b=2+d(d-1)^2,\qquad p=bD_0.
\]
Choose all \(y_i\) on a common lattice \(Q^{-1}\mathbb Z^d\) with \(Q\le C_H s^{-b}\). Require nonvanishing of these integer-coefficient polynomials in the vertex coordinates:
* every affine \(d\)-dimensional determinant of \(d+1\) distinct labels;
* every nonidentically-zero \((d-1)\)-minor of a matrix of \(d-1\) unnormalized facet-normal candidates, a candidate being the cofactor vector of the \(d-1\) differences from any ordered \(d\)-tuple of vertex labels.

The polynomial degrees are at most \(D_0\); their number is \(O_d(N^{d(d-1)})\). Their product (omitting identically zero polynomials) is nonzero. Each coordinate has an allowed interval of length \(\asymp_H s^2\) whose product box lies in the stipulated small perturbation ball. Choose the common denominator so that every coordinate interval contains more lattice samples than the total degree of the product, possible with the above bound on \(Q\). A nonzero polynomial cannot vanish on this product grid (induct on the variables using the one-variable root bound), so deterministic finite enumeration finds a choice. Each required nonzero polynomial value now has modulus at least \(Q^{-D_0}\ge c_Hs^p\).

Let \(P=\operatorname{conv}(y_1,\ldots,y_N)\). For \(s\) small and the jitter constant small enough, (1) implies \((y_i-y_j)\cdot u_i\ge c_H |u_i-u_j|^2\) for \(j\ne i\), and \(|y_i-y_j|\le C_H|u_i-u_j|\) by the Lipschitz estimate and separation. Thus \(y_i\) is uniquely exposed for directions \(u_i+w\), \(w\perp u_i,\ |w|\le c_H s\). Every label is a vertex and \(P\) is full-dimensional and simplicial by the affine determinant conditions. The \(s\)-net and Taylor’s formula for the support of \(H\) give \(d_H(H,P)\le C_H s^2\): at any \(u\) a net normal within \(C_ds\) has supporting point with support deficit \(O_H(s^2)\). Moreover every support point of \(P\) at \(u\) belongs to \(X_H(u)+C_Hs B^d\). For each vertex supporting there, \(h_H(u)-x_i\cdot u\le C_Hs^2\), so (1) (with \(u\) in place of the first normal) gives \(|u-u_i|\le C_H s\). Convex combinations obey the same bound.

## 2. Stability of indecomposability at the mesh

Define the defect \(D(K)=\sup_{A+B=K}\inf_{0\le\lambda\le1,\ a\in\mathbb R^d}d_H(A,\lambda K+a)\), for nonempty compact convex summands. If \(D(K)=0\), then every \(A\) is a translate of some \(\lambda K\) (bounded translations along any approximating sequence and compactness of \([0,1]\) suffice for attainment); support subtraction gives the matching conclusion for \(B\). This is indecomposability, with point summands allowed.

Suppose \(d_H(K,P)\le\delta\) for \(P\) above, and \(K=A+B\). Translate the summands in opposite directions to put \(0\) in \(A\), so \(B\subset K\) and both summands are uniformly bounded by the diameter and radius bounds of \(K\). Choose support points \(a_i,b_i\) of \(A,B\) in directions \(u_i\). The point \(z_i=a_i+b_i\) supports \(K\) at \(u_i\). Since \(h_P\) is linear with gradient \(y_i\) on its indicated normal patch, testing \(z_i-y_i\) against \(u_i\) and \(u_i\pm c_Hs\, w\) for all unit \(w\perp u_i\), using the homogeneous support error bound \(|h_K(v)-h_P(v)|\le\delta|v|\), gives
\[
 |z_i-y_i|\le C_H\delta/s.
 \tag{2}
\]
For a facet \(F\) incident to \(y_i\), with outer unit normal \(n_F\), the two nonnegative support deficits of \(a_i,b_i\) at \(n_F\) add to \(h_K(n_F)-n_F\cdot z_i\le C_H\delta/s\), since \(h_P(n_F)=n_F\cdot y_i\).

For an edge \(e=[y_i,y_j]\), its incident facet normals span \((y_j-y_i)^\perp\); this follows from the active facet inequalities defining its minimal face. Select \(d-1\) independent such normals. Some \((d-1)\)-minor of their unnormalized rows is nonzero, so its modulus is at least \(c_Hs^p\) by the grid choice. Normalizing the rows divides by factors bounded above independently of \(s\). The rows are bounded, so their least nonzero singular value is at least \(c_Hs^p\) (use the nonsingular square column submatrix and its determinant). As the component of \(a_j-a_i\) along each such normal is \(O_H(\delta/s)\), write
\[
 a_j-a_i=\lambda_e(y_j-y_i)+O_H(\delta s^{-p-1}).
 \tag{3}
\]
Every triangle face has two independent side vectors with wedge of norm at least \(c_Hs^p\): complete its three vertices to any \(d+1\) labels and bound the other \(d-2\) vector lengths in the full affine determinant. Add (3) around the oriented triangle and eliminate one side by its closure relation. The resulting two-column matrix has least singular value \(\ge c_Hs^p\), so its three scales differ pairwise by \(O_H(\delta s^{-2p-1})\).

The edge family is connected by triangle adjacency: at a given vertex the graph of its vertex figure is connected, and each of its edges represents a two-face, here a triangle; then use connectivity of the graph of \(P\). There are at most \(N^2\) edges. Choosing one scale \(\lambda\), all scales differ from it by \(O_H(N^2\delta s^{-2p-1})\). Integrate (3) over paths of at most \(N\) graph edges from one base vertex. With
\[
 q=2p+1+3(d-1),\qquad M=q+2,
\]
this proves \(a_i=a_*+\lambda(y_i-y_*)+O_H(\delta s^{-q})\) at every vertex. By (2), the corresponding \(b_i\) formula has scale \(1-\lambda\). Choose two sample normals close to opposite, which make \((y_i-y_j)\cdot u_i\ge c_H>0\) by (1). The supporting inequalities \((a_i-a_j)\cdot u_i\ge0\) and \((b_i-b_j)\cdot u_i\ge0\) show that \(\lambda\) lies within \(C_H\delta s^{-q}\) of \([0,1]\). Clip it into this interval. At the sampled \(u_i\) the support of \(A\) is now within \(C_H\delta s^{-q}\) of the support of a translated \(\lambda P\), with translation bounded by the radius bounds. Both supports are uniformly Lipschitz, so passing to all \(u\) costs \(C_Hs\). Finally replace \(P\) by \(K\) at error at most \(\delta\). We have proved uniformly over all decompositions
\[
 d_H(K,P)\le s^M\quad\Longrightarrow\quad D(K)\le C_H s.
 \tag{4}
\]
The exponent \(M\) depends on the dimension alone, not on the curvature bounds of \(H\).

## 3. Smooth insertion in both support norms

Set \(\delta=s^M\). Let \(H'\) be obtained by averaging \(P\)'s support over a smooth nonnegative rotational mollifier supported within rotation distance \(\tau=c_H\delta\) of the identity, then adding \(\tau B^d\), with \(c_H\) chosen small. Support Lipschitz bounds give \(d_H(H',P)<\delta/4\). Spherical differentiation of the mollified support gives \(\|Q_{h_{H'}}\|\le C_H\tau^{-2}\), by differentiating the scaled smooth kernel, and positivity of the support Hessian of the averaged body gives \(Q_{h_{H'}}\ge\tau I\). Thus \(H'\) is \(C^\infty\) of positive curvature. Its support-point map is the average of the rotated-back support-point maps plus \(\tau u\) (differentiate almost everywhere inside the rotation average; for each \(u\) the sampled normal has a smooth density). The last assertion of §1 and Lipschitz continuity of \(X_H\) give
\[
 \|X_{H'}-X_H\|_\infty\le C_Hs,\qquad \operatorname{Lip}(X_{H'})\le C_H\tau^{-2}.
 \tag{5}
\]

The polarity estimate is not inferred by differentiating an arbitrary Hausdorff approximation. For a smooth positive-curvature body \(J\) with \(rB^d\subset J\subset RB^d\), put \(F_J(u)=X_J(u)/|X_J(u)|\). This maps normals diffeomorphically to radial directions. Its differential on \(u^\perp\) is \(Q_{h_J}\) followed by orthogonal projection into \(F_J(u)^\perp\) and division by \(|X_J(u)|\). That projection loses a factor at most the reciprocal of \(u\cdot F_J(u)= h_J(u)/|X_J(u)|\ge r/R\). Thus if \(Q_{h_J}\ge k I\), the inverse map has Lipschitz bound \(C_{r,R}/k\). The polar support-point map at \(v=F_J(u)\) is \(u/h_J(u)\), since it is the polar supporting point paired with \(X_J(u)\). The map \(u\mapsto u/h_J(u)\) has uniform Lipschitz bound in terms of \(r,R\). It follows that \(\operatorname{Lip}(X_{H'^\circ})\le C_H\tau^{-1}\). Also \(F_{H'}\) differs uniformly from \(F_H\) by \(O_H(s)\) from (5); applying the **fixed** \(F_H^{-1}\) bounds the difference of inverse maps in supremum norm by \(O_H(s)\), independently of the small lower curvature-radius bound of \(H'\). Hence \(\|X_{H'^\circ}-X_{H^\circ}\|_\infty\le C_Hs\).

The support and its spherical gradient are the respective normal and tangential parts of \(X\). Interpolating these supremum and Lipschitz bounds (for any bounded Lipschitz field \(Z\), \([Z]_\alpha\le(2\|Z\|_\infty)^{1-\alpha}\operatorname{Lip}(Z)^\alpha\)) gives
\[
 \|h_{H'}-h_H\|_{C^{1,\alpha}}
   +\|h_{H'^\circ}-h_{H^\circ}\|_{C^{1,\alpha}}
 \le C_H s^{1-(2M+1)\alpha}.
 \tag{6}
\]
We may take any fixed \(0<\alpha<1/(2M+1)\), for example \(\alpha_d=1/(4M+2)\).

## 4. Iteration and what is explicit

Start with a smooth positively curved \(H_0\) containing the origin, e.g. the unit ball. At stage \(k\) apply §§1–3 to \(H=H_{k-1}\) with \(s=s_k\) small enough that \(C_H s_k<2^{-k}\), the two norm changes in (6) are summable, and the Hausdorff displacement is at most \(2^{-k-3}\min(1,\delta_1,\ldots,\delta_{k-1})\), with \(\delta_i=s_i^M\). Scale the initial change budget down if needed to keep a fixed common positive inradius. This is possible by (6). Let \(P_k,H_k\) be the chosen \(P,H'\). For every \(k\), \(H_k\) is within \(\delta_k/4\) of \(P_k\) and all subsequent displacements sum to less than \(\delta_k/4\). The limit \(K\) therefore satisfies (4) at every stage, giving \(D(K)\le2^{-k}\) for every \(k\). The uniform support and polar-support limits coincide with \(h_K,h_{K^\circ}\); polarity is Hausdorff continuous under the common inradius bound. Both limits are \(C^{1,\alpha}\) by the summable norm changes. Differentiable support gives a unique supporting point in each direction, hence strict convexity, on both sides. The gauge of \(K\) is \(h_{K^\circ}\), homogeneous of degree one; its gradient does not vanish on the level one by Euler's identity. The implicit function theorem gives \(C^{1,\alpha}\) boundary for \(K\), and the same applies to \(K^\circ\).

The recursion is deterministic and gives a rational polytope approximation at any tolerance, not just a genericity choice. One can use dyadic meshes, deterministic greedily separated nets from normalized rational lattice directions, rational boxes around computed support points, and lexicographic search of the finite product grid. Polynomial identity and evaluations in §1 can be tested symbolically and rationally. Fix the rotational kernels by scaling one nonnegative smooth bump in a fixed local chart of the rotation group. At each step the support and its derivatives are computable by compact integration of the given polytope support against this explicit kernel and its derivatives; known Lipschitz bounds on the polytope support and smooth kernel modulus give rigorous quadrature bounds. The input radius and curvature-radius bounds can be chosen conservatively from the inradius budget, the added ball and the differentiated-kernel upper bound. All constants in §§1–3 are obtained from these bounds and the fixed dimension and kernel, so a sufficiently small dyadic \(s_k\) can be chosen by finite inequalities; no effectiveness of an abstract residual-set intersection is required. The tails above give \(d_H(P_k,K)<\delta_k/2\) (also impose \(s_k<2^{-k}\)). The shape is given by this convergent construction, not claimed to have a closed-form algebraic boundary.