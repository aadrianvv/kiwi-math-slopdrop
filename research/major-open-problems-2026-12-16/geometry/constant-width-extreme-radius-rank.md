# Curvature criteria for Minkowski extremality, and typical bodies of constant width

17 December 2026. The three-dimensional sufficient direction of Hynd's curvature conjecture, not the biconditional. Two independent sufficient conditions apply to general fixed-difference-body fibers. The second gives generic extremality in every dimension using Bárány–Schneider's curvature theorem.

## 1. Setup and statements

For an origin-symmetric convex body \(D\subset\mathbb R^n\) with \(C^{1,1}\) support function on \(S^{n-1}\), consider the Minkowski-convex family
$$
\mathcal F_D=\{K: K\text{ is a convex body and }K+(-K)=D\},
$$
modulo translation. For a spherical support function \(h\) write \(R_h=\nabla_S^2h+hI\) on the tangent space to the unit sphere. The spherical support functions \(h_K\) for \(K\in\mathcal F_D\) are \(C^{1,1}\), as shown below. Write \(A=R_{h_K}\) and \(M=R_{h_D}\), so that \(0\le A\le M\) a.e.

**Theorem A (rank criterion).** Let \(n\ge3\). Suppose
$$
\dim\bigl(\ker A(u)+\ker(M(u)-A(u))\bigr)\ge n-2
\quad\text{for a.e. }u\in S^{n-1}.                                        \tag{1}
$$
Then \(K\) is extreme in \(\mathcal F_D\) modulo translations. If \(M\) is positive definite a.e., (1) means that at most one eigenvalue of \(M^{-1/2}AM^{-1/2}\) lies strictly between 0 and 1 at almost every normal. For constant width one, \(D\) is the unit ball and \(M=I\); in \(n=3\), (1) is exactly Hynd's condition \(r_{\min}(u)=0\) or \(r_{\max}(u)=1\) a.e. Thus this proves that condition **sufficient** in the original dimension. It asserts no necessary condition.

**Theorem B (area-measure criterion).** In any \(n\ge2\), if \(A(u)\) is singular or is exactly \(M(u)\) for almost every unit normal, then \(K\) is extreme in \(\mathcal F_D\) modulo translations. In particular, the width-one bodies that are extreme modulo translation form a comeagre subset of the Hausdorff space in every dimension. Equivalently, the Steiner-centered Hausdorff space has a comeagre subset of ordinary extreme points. The last assertion uses the existing curvature theorem of Bárány and Schneider.

## 2. Fixed-difference regularity and pointwise kernel inheritance

The degree-one homogeneous supports \(H_K,H_D\) satisfy \(H_K(x)+H_K(-x)=H_D(x)\) and are convex. On local Euclidean balls away from the origin \(H_D\) is \(C^{1,1}\) by its spherical regularity, so \(0\le D^2H_K\le D^2H_D\) as matrix-valued distributions: the difference is the Hessian of the convex function \(H_K(-x)\). Positive Hessian measures dominated in each real direction by bounded densities have bounded densities themselves, by polarization. It follows locally that \(H_K\) has bounded weak second derivatives and is \(C^{1,1}\) (for example, take local mollifications, with uniform Hessian bounds and a locally uniformly convergent gradient subsequence). This applies to all members of the fiber. On a unit tangent plane the restriction of the homogeneous Hessian is \(R_h\), yielding the asserted a.e. semidefinite order. In the case \(D\) is the ball, this is the usual a.e. curvature-radius matrix of a constant-width body, with eigenvalues in \([0,1]\) in the same sense as Hynd.

Take any nontrivial convex coefficient \(0<\lambda<1\) and suppose \(K=(1-\lambda)K_0+\lambda K_1\) in the fiber; for equality modulo translations, translate one of the representatives to make it exact. Let \(A_i=R_{h_{K_i}}\), so \(A=(1-\lambda)A_0+\lambda A_1\), with every \(A_i\) in \([0,M]\). If \(v\in\ker A\), the two nonnegative terms \(\langle A_i v,v\rangle\) must both vanish, and PSD implies \(A_0v=A_1v=0\). Applying the same argument to \(M-A\) gives \(A_0v=A_1v=Mv\) for \(v\in\ker(M-A)\). Thus
$$
\ker A+\ker(M-A)\ \subseteq\ \ker(A_1-A_0)                                    \tag{2}
$$
a.e. The difference \(f=h_{K_1}-h_{K_0}\) is odd, because the even width function is fixed. If \(M\) is positive definite, congruence by \(M^{-1/2}\) maps the two kernels by the same invertible map, so their sum has the dimension of the direct sum of the 0- and 1-eigenspaces of the normalized matrix. This proves the eigenvalue interpretation of (1).

## 3. Proof of Theorem A

Let \(m=n-1\ge2\) and write \(B=R_f\). By (1)–(2), \(B\) has rank at most one a.e., hence \(\sigma_2(B)=0\) a.e., where \(\sigma_2\) is the second elementary symmetric polynomial of the eigenvalues. For every \(f\in W^{2,2}(S^m)\), the integrated Bochner identity on the unit sphere gives
$$
\begin{aligned}
2\int_{S^m}\sigma_2(R_f)
&=\int_{S^m}\Big((\Delta f)^2-|\nabla^2 f|^2
    +2(m-1)f\Delta f+m(m-1)f^2\Big)\\
&=(m-1)\int_{S^m}\big(m f^2-|\nabla f|^2\big).                         \tag{3}
\end{aligned}
$$
For smooth functions, the first equality is \(2\sigma_2=(\operatorname{tr}R)^2-\operatorname{tr}(R^2)\) and the second is \(\operatorname{Ric}=(m-1)I\) in the integrated Bochner formula, followed by integration by parts. Smooth approximation in \(W^{2,2}\) proves (3) as stated, since each quadratic term is \(L^1\)-continuous under \(L^2\) convergence of its factors; no smoothness of a direction-wise saturated set is used. The odd \(f\) in §2 belongs even to \(C^{1,1}\) and has mean zero. Since \(\sigma_2(B)=0\), (3) gives equality in the spherical Poincaré inequality with first nonzero eigenvalue \(m\). Equality holds only for the first spherical harmonics \(u\mapsto p\cdot u\). Thus the two support functions differ only by a translation and the original decomposition is trivial.

**Quantitative midpoint form (optional).** If \(D=B^n\) and \(K=(K_0+K_1)/2\), write \(g=(h_{K_1}-h_{K_0})/2\) and \(\widetilde g=g-\Pi_1 g\), where \(\Pi_1\) projects onto the first harmonics. Let \(r_i(u)\) be the radii of \(K\) and \(s_i=\min(r_i,1-r_i)\); let \(s_{(2)}\) be the second largest of these numbers. Then
$$
\int_{S^m}|\nabla\widetilde g|^2\le C_m\int_{S^m}s_{(2)}.                   \tag{4}
$$
Indeed \(B=R_g\) satisfies \(-A\le B\le A\) and \(-(I-A)\le B\le I-A\). In an eigenbasis of \(A\), these imply \(|B_{ii}|\le s_i\) and
\(|B_{ij}|^2\le\min\{r_i r_j,(1-r_i)(1-r_j)\}\), by applying the operator-norm bound of the normalization \(A^{-1/2}BA^{-1/2}\) and its \(I-A\) counterpart (add \(\delta I\) and let \(\delta\downarrow0\) if singular). Each of these products' minimum is at most \(\min(s_i,s_j)\), since it is separately \(\le r_i,1-r_i,r_j,1-r_j\). Hence the absolute second elementary symmetric function, the sum of \(B_{ii}B_{jj}-B_{ij}^2\) over \(i<j\), is at most \(2\sum_{i<j}\min(s_i,s_j)\le 2{m\choose2}s_{(2)}\). In (3) with \(\widetilde g\), \(R_{\widetilde g}=R_g\). Oddness and projection remove harmonics of degrees 0 and 1; the next allowed degree 3 has eigenvalue \(3(m+2)>m\). Equation (3) and the last bound give (4).

## 4. Area measures and the generic consequence

The surface area measure of a convex body with \(C^{1,1}\) support \(h\) has density \(\det R_h\) with respect to spherical area. One way to see that no singular part is missed is the area formula for the Lipschitz inverse Gauss map \(X_h(u)=h(u)u+\nabla_Sh(u)\). It maps onto the boundary because every support face is a singleton for differentiable \(h\). Surface-almost every boundary point of a convex body has a unique normal, so the inverse Gauss parametrization counts this point exactly once for surface measure purposes. Its tangential Jacobian is \(\det R_h\) a.e., by \(R_h\ge0\). The area formula with the normal restricted to any Borel set proves the claimed density.

Under the hypothesis of Theorem B, if \(A(u)\) is singular then all \(A_i(u)\) are singular by the kernel inheritance in §2, so their determinants are zero. If \(A(u)=M(u)\), the PSD matrices \(M-A_i\) average to zero, hence \(A_i(u)=M(u)\) for both \(i\). Therefore the two surface area measures coincide. Classical Minkowski uniqueness for convex bodies of nonempty interior forces \(K_0,K_1\) to be translates. This proves Theorem B's first assertion.

For width one, [Bárány–Schneider, *Typical curvature behaviour of bodies of constant width*, Adv. Math. 272 (2015), Theorem 1.1](https://doi.org/10.1016/j.aim.2014.10.025) says that a typical body has spherical-a.e. either all radii equal to 1 or at least one radius zero (see also [author PDF](https://home.mathematik.uni-freiburg.de/rschnei/Constantwidth.rev.pdf#page=2)). This is exactly Theorem B with \(M=I\). Their typicality is Baire category in the Hausdorff space \(W_1^n\) (their §2 and proof of Theorem 6.2); the exceptional set is meagre. Thus the set of nonextreme bodies is meagre. For the translation quotient, take the continuous Minkowski-additive Steiner point as origin. The map from the unnormalized space to the normalized space times \(\mathbb R^n\), sending \(K\) to its centered representative and its Steiner point, is a homeomorphism. The translation-invariant exceptional set is the product of the normalized exceptional set with \(\mathbb R^n\). Meagreness of that product implies meagreness of the normalized set by Kuratowski–Ulam (or the meagre sections theorem); the centered space is compact and metrizable by uniform boundedness and Blaschke selection. Thus the corollary is literal comeagreness, not a claim about a probability law or density of smooth examples.

## 5. Primary scope and priority

- [Hynd, *On Extreme Constant Width Bodies in R³*, Discrete Comput. Geom., §6](https://doi.org/10.1007/s00454-025-00779-6) gives the exact three-dimensional conjecture. Its Theorems A–C treat Meissner polyhedra and axial examples, and Proposition 6.3 gives a sufficient condition for nonextremality when both radii stay uniformly interior on an open patch. These do not state the global sufficiency of the a.e. saturation condition. [Ali Uyar's 2 December 2026 technical note and Lean report](https://aliuyar.dev/math/hynd-constant-width-extreme-disproof-lean4/) concerns an asserted counterexample to the **opposite** (necessary) direction; our proof does not assume or recheck that report.
- The planar complete criterion is [Kallay, *Reconstruction of a plane convex body from the curvature of its boundary* (1974)](https://doi.org/10.1007/BF02882234), and the more general planar fixed-width-function criterion is also classical; see [Moreno–Schneider, Remark p. 18](https://home.mathematik.uni-freiburg.de/rschnei/Space.diam.rev.pdf#page=18) for the planar scope. Our Bochner proof needs \(m\ge2\) and is not a new planar characterization.
- Bárány–Schneider's existing result is the application of the curvature pattern to a typical body, rather than our area-measure extremality deduction. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., §3.3, relative indecomposability, lists density in arbitrary dimension as open there. Hynd's introduction explicitly records density in dimension 3 from Meissner polyhedra, and in the plane from Reuleaux polygons. In a compact metric convex fiber the extreme set is a \(G_\delta\): nonextremes are a countable union of compact subsets given by midpoints of pairs separated by a fixed positive distance after normalization. Thus genericity in dimensions 2 and 3 already follows from known density and should not be promoted as new. The all-dimensional area-measure criterion is an independent proof with potential new scope \(n\ge4\); targeted searches did not find the deduction already stated. Priority is provisional.
