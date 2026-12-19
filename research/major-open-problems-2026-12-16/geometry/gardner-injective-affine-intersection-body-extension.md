# An injective affine extension of the intersection body in every dimension at least three

**Source and scope.** Richard Gardner’s question in [AIM, *Sections of Convex Bodies* (August 2013), §6, printed p. 3](https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=3) asks for a continuous operator from all convex bodies to origin-symmetric convex bodies, injective modulo translations and central reflection, agreeing on the centered symmetric subclass with the intersection-body operator. The printed term “affine invariant” is interpreted by the natural law of that operator: translation invariance and \(F(AK)=|\det A|A^{-T}F(K)\). The original wording cannot mean literal invariance under all invertible affine changes, since dilations of a ball already change its intersection body. There is no valuation requirement. [Haberl’s nonsymmetric \(L_p\) construction (2008), Theorem 7 and ensuing discussion](https://dmg.tuwien.ac.at/haberl/lp%20intersection%20bodies.pdf#page=16) is an important neighboring injectivity result, but with nonsymmetric outputs and a different operator, not this extension.

**Theorem.** For every \(n\ge3\), there is a Hausdorff-continuous map \(F:\mathcal K^n\to\mathcal K^n_{\mathrm{os}}\) such that
\[
 F(AK+b)=|\det A|A^{-T}F(K),\qquad
 F(K)=I K\quad(K=-K),\qquad
 F(K)=F(L)\iff L=b+K\text{ or }L=b-K.
\]
Here \(A\) is any invertible real linear map, and \(I K\) has radial function \(u\mapsto |K\cap u^\perp|_{n-1}\). In dimension \(2\) no injective extension exists even with the equivariance and continuity requirements dropped. The positive construction in fact gives a homeomorphism of the indicated quotient onto its image.

The idea is to write shape information into the exact **derivative jumps of a polar support function**. Genuine intersection bodies have at most countably many such directions. A marker on submersion level hypersurfaces both distinguishes the new outputs and encodes the input in a way that survives an arbitrary projective change of direction.

## 1. Countable singularity bound for genuine intersection bodies

For a convex \(K\) containing zero in its interior, \(\rho_K=1/h_{K^\circ}\) on the sphere and this is Lipschitz. Its nondifferentiability set \(N\) has \(\sigma\)-finite \(\mathcal H^{n-2}\). For completeness, on the chart \(u=(z,1)/\sqrt{1+|z|^2}\), the support restricted to \((z,1)\) is convex in \(z\), and multiplying by the positive smooth normalization and taking a reciprocal do not change differentiability. For a finite convex function of \(m=n-1\) variables, a nonsingleton subgradient can be covered by countably many conditions of the form “the subgradient meets both balls about rational \(p_+\) and \(p_-\) of rational radius \(\epsilon<|p_+-p_-|/4\).” On each such subset, applying subgradient monotonicity to opposite choices at \(x,y\) gives
\[
 |(p_+-p_-)\cdot(x-y)|\le 2\epsilon|x-y|.
\]
Thus it is a Lipschitz graph over a subset of the perpendicular \((m-1)\)-plane, and its intersection with a bounded chart piece has finite \(\mathcal H^{m-1}\). Use countably many chart pieces. The differentiability and nondifferentiability sets here are Borel, as is also seen from the one-sided convex difference quotients.

Now let \(K=-K\). For all but countably many unoriented normals \(u\), \(\mathcal H^{n-2}(N\cap u^\perp)=0\): the equators of any two different normals meet in a lower-dimensional subset, so their positive-measure intersections with \(N\) are pairwise disjoint modulo null sets in a \(\sigma\)-finite measure space. Near any remaining normal \(u\), use a smooth local family of rotations \(R_v\) taking \(u\) to \(v\). In
\[
 \rho_{I K}(v)=\frac{1}{n-1}\int_{S^{n-1}\cap u^\perp}\rho_K(R_v x)^{n-1}\,d\mathcal H^{n-2}(x),
\]
the integrand is differentiable at \(v=u\) for almost every \(x\), and its difference quotient is uniformly bounded by Lipschitz continuity. Dominated convergence along any sequence \(v\to u\) gives the full derivative at \(u\). By Busemann’s theorem \(I K\) is convex, so \(h_{(I K)^\circ}=1/\rho_{I K}\) is differentiable off a countable set on the sphere. Separately, \(I\) is injective on the symmetric class: the spherical equator transform in the display is injective on even continuous functions (its multiplier on each even spherical-harmonic degree is nonzero).

## 2. A single analytic even code for an entire support function

There is an \(O(n)\)-equivariant map \(D\mapsto f_D\) from bodies to even real-analytic functions on the sphere with the following properties:
\[
 f_D=f_E\ \Longleftrightarrow\ E=\pm D,\qquad
 D\mapsto f_D\text{ is continuous in the uniform norm},\qquad
 \sup_D\|f_D\|_{C^2}<\infty,\quad \sup_D\|f_D\|_\infty<1/2.
\]
Moreover \(f_D\) is nonconstant when \(h_D\) is nonconstant.

To construct it, take the spherical-harmonic components of \(h_D\) and represent them by real homogeneous harmonic polynomials \(P_k\) of degree \(k\). Normalize each by \(P_k\mapsto P_k/(1+\|P_k\|_{L^2(S^{n-1})})\); this is continuous, injective, equivariant, sign-preserving and uniformly bounded in each finite degree. Use the same \(P_k\) notation for the normalized polynomials. Write \([Q]_{\mathrm{top}}\) for the degree-\(\deg Q\) harmonic part of a homogeneous polynomial \(Q\); equivalently it is the harmonic representative of \(Q\) modulo \(z_1^2+\cdots+z_n^2\). The latter quadratic is irreducible over \(\mathbb C\) when \(n\ge3\) (a product of two linear factors would have rank at most two), so the quotient ring is a domain.

Include the normalized constant coefficient. Enumerate the countably many single positive degrees and pairs of distinct odd degrees. To each single degree \(k\) assign, in a distinct new even degree, the component \([P_k^r]_{\mathrm{top}}\), using odd \(r\) for even \(k\) and even \(r\) for odd \(k\). To a pair \(k,\ell\) of odd degrees assign \([P_k^rP_\ell^s]_{\mathrm{top}}\), with \(r,s\) odd and total degree \(rk+s\ell\) a distinct new even degree. Such choices are possible greedily with degrees tending to infinity. Multiply each component by a fixed scalar \(c_j>0\) small enough that its complex polynomial supremum on \(|z|\le j+2\) is at most \(2^{-j-4}\), uniformly in \(D\); these suprema were finite before choosing \(c_j\) by finite dimensionality and the coefficient normalization. Give the constant component weight \(1/8\). The sum converges uniformly on compact complex sets and has uniform \(C^2\) bounds on the sphere by complex differentiation on a fixed neighborhood. It is an even analytic function, and by uniform summability and continuity of individual harmonic components it depends continuously on \(D\).

All code components are separately recovered by harmonic projection. In a single degree, equality of top powers means \(P_k^r=\widetilde P_k^r\) in the complex quotient. Factoring the difference of powers in that domain gives \(P_k=\zeta\widetilde P_k\) modulo the quadratic for an \(r\)th root of unity; harmonic representatives and reality imply equality for odd \(r\), and equality up to sign for even \(r\). A zero component cannot be confused with a nonzero one. Pair components impose equal relative signs for all nonzero odd degrees, since the exponents are odd and their product in the quotient is nonzero. Thus all even degrees agree and all odd degrees have one common sign, proving exactly the stated injectivity modulo central reflection. The domain property also shows that any nonzero positive degree makes the code nonconstant. The construction is equivariant since every operation (norm, harmonic projection, products) is orthogonal-equivariant.

## 3. Convex support marker and uniqueness under changes of coordinates

Enumerate the rationals in \((-1,1)\) without repetition as \(q_j\), \(j\ge1\). Set \(a_j=2^{-j^2}\), and put \(\psi(s)=\sum_j a_j(s-q_j)_+\). At \(s=q_j\) the one-sided derivatives differ by \(a_j\), and at all other values \(\psi\) is differentiable. These assertions follow by bounded convergence in the difference quotients using \(\sum_j a_j<\infty\).

For every code \(f=f_D\), \(C+\psi(f)\) is a positive even support function if \(C\) is a sufficiently large dimensional constant. Indeed put \(c=C/\sum a_j\). The uniform \(C^2\) bound ensures \(c+f-q_j>0\) and \(\nabla_S^2 f+(c+f-q_j)I>0\) for all \(D,j\); the one-homogeneous extensions are convex (the Hessian on the tangent space is this matrix, and the extension is convex on lines through zero as well). Each \(c+(f-q_j)_+\) is the maximum of two supports, hence the support of a convex hull. Their positively weighted uniformly convergent sum is a support. This also establishes the uniform support bound and continuity of the marker.

We need a uniqueness fact allowing smooth background and a positive smooth multiplicative factor. Suppose \(f,g\) are nonconstant real-analytic functions on \(S^{n-1}\) taking values in \((-1,1)\), \(W,V\) are positive smooth functions, and
\[
 b+W\psi(f)=\widetilde b+V\psi(g)                                      \tag{1}
\]
with smooth backgrounds \(b,\widetilde b\). Then \(f=g\), and \(W=V\) on a nonempty open set (globally if both weights are analytic). First, the nondifferentiability set of \(b+W\psi(f)\) is precisely
\[
 \bigcup_j\{u:f(u)=q_j,\ d f(u)\ne0\}.                               \tag{2}
\]
At a regular point this follows from the one-sided jump along a transverse curve. At non-level points use the ordinary chain rule, and at \(d f=0\) the Lipschitz estimate for \(\psi\) gives differentiability with derivative zero for the composition. Positivity of \(W\) and addition of a smooth background do not change this characterization.

Take a product coordinate box \((s,y)\) in the nonempty intersection of the open dense regular sets of the analytic \(f,g\), with \(f(s,y)=s\). For each \(s=q_j\) in the box, equality of (2) for the two sides forces \(g(s,y)\) to take only countably many values as \(y\) varies. Since the \(y\)-box is connected, \(g\) is constant on that leaf. Density and continuity imply \(g(s,y)=\chi(s)\) for every \(s\) in the box, where \(\chi\) is smooth and \(\chi'\ne0\). On a smaller compact interval in that box choose one fixed interior \(y\). Comparing transverse derivative jumps in (1), at \(s=q_j\) with \(\chi(q_j)=q_k\), gives
\[
 \frac{a_j}{a_k}=\frac{V(q_j,y)|\chi'(q_j)|}{W(q_j,y)}.              \tag{3}
\]
The right side is bounded above and below by positive constants there. For any fixed such bounds and sufficiently large \(j,k\), the left side can be in those bounds only if \(j=k\): consecutive ratios \(a_j/a_{j+1}\) tend to infinity. Removing finitely many \(q_j\) and preimages under the strictly monotone \(\chi\) of finitely many \(q_k\) leaves a dense set in the interval. Therefore \(\chi(s)=s\) on the interval. Real-analytic continuation gives \(f=g\) on the connected sphere. Comparing jumps again throughout the smaller box and using density gives \(W=V\) on that open box. This proves the fact. Also any one nonconstant analytic \(f\) has a submersion box with a nonempty rational level, whose \((n-2)\)-dimensional leaf is uncountable for \(n\ge3\).

## 4. Normalization, construction, and recovery

For a body \(K\), let \(c_K\) be its uniform-volume centroid, \(M_K\) the positive symmetric square root of its covariance, and \(D_K=M_K^{-1}(K-c_K)\), which has centroid zero and identity covariance. For such normalized \(D\) put \(S_D=(D+(-D))/2\) and \(\delta_D=\min(1,d_H(D,-D))\). Thus \(\delta_D=0\) exactly on the symmetric subclass, and \(\delta_D\) is continuous and orthogonally invariant.

Let \(P_t\) be the smoothing of a support function on the sphere by averaging rotations with a nonnegative smooth probability density on \(SO(n)\) supported in \(\|R-I\|_{\mathrm F}<t\), depending smoothly on \(t>0\), constructed from a smooth bump in \(\|R-I\|_{\mathrm F}^2/t^2\) and normalized; for \(t=0\) set \(P_0=\mathrm{Id}\). This averaging preserves support functions and pointwise positive bounds. It is equivariant under all orthogonal maps by conjugation invariance of the density, sends continuous functions to smooth functions when \(t>0\) (differentiate the smooth density after changing integration variables on the group), and tends uniformly to the identity on continuous functions as \(t\downarrow0\).

Define \(F_0(D)\) by its polar support
\[
 h_{F_0(D)^\circ}=P_{\delta_D}h_{(I S_D)^\circ}
                         +\delta_D\big(C+\psi(f_D)\big),\qquad
 F(K)=|\det M_K|\,M_K^{-T}F_0(D_K).                                \tag{4}
\]
Both summands in the first equation are even supports, the first is bounded below by a positive constant for each \(D\), so the result is in the origin-symmetric convex class. Continuity of radial functions and polar supports under Hausdorff convergence among bodies containing zero in their interiors gives continuity of \(I S_D\) by the integral in §1. The input centroids and covariance matrices are continuous by dominated convergence of moments (convex boundaries have zero volume). All remaining ingredients in (4) are continuous, including at a symmetric body since averaging tends to the identity there and the uniformly bounded marker is multiplied by \(\delta_D\to0\).

For \(K'=AK+b\), one has \(|\det M_{K'}|=|\det A||\det M_K|\) and \(Q=M_{K'}^{-1}AM_K\in O(n)\). Then \(D_{K'}=QD_K\), \(F_0(QD_K)=QF_0(D_K)\), and \(M_{K'}^{-T}Q=A^{-T}M_K^{-T}\), giving the asserted affine law. On \(K=-K\), \(F_0(D_K)=I D_K\); the section Jacobian \(|\det A|/|A^Tu|\) gives the usual \(I(A D)=|\det A|A^{-T}I D\), hence \(F(K)=I K\).

Write \(\tau_M(u)=M^Tu/|M^Tu|\) and \(w_M(u)=|\det M|^{-1}|M^Tu|\). The polar support after the last linear change in (4) is \(w_{M_K}\, h_{F_0(D_K)^\circ}\circ\tau_{M_K}\). For a nonsymmetric body this is exactly a smooth background plus
\[
 W_K\psi(g_K),\qquad W_K=\delta_{D_K}w_{M_K},\qquad
 g_K=f_{D_K}\circ\tau_{M_K}.
\]
The weight is positive analytic, and the argument is nonconstant analytic. By §3 this polar support is nondifferentiable at uncountably many directions, whereas a symmetric input has only countably many such directions by §1. Thus the images of the two classes cannot coincide. For two symmetric inputs, centering and injectivity of \(I\) already give the conclusion.

If two nonsymmetric inputs have the same image, §3 gives \(g_K=g_L\) and \(W_K=W_L\). Squaring the second identity yields proportional positive quadratic forms \(M_K M_K^T\) and \(M_L M_L^T\); their positive symmetric square roots are therefore proportional: \(M_L=\lambda M_K\) for some \(\lambda>0\). The direction maps \(\tau_{M_K},\tau_{M_L}\) now agree, so \(f_{D_K}=f_{D_L}\) and \(D_L=\pm D_K\) by §2. In particular \(\delta_{D_L}=\delta_{D_K}\). Equality of weights then reads \(\lambda^{1-n}=1\), hence \(\lambda=1\). Reintroducing the centroids proves the required injectivity. Conversely the affine law and output symmetry identify each translate and central reflection.

## 5. Dimension two and the topology of the inverse

In the plane \(I K=2 J K\) for every origin-symmetric convex body \(K\), where \(J\) is a quarter turn, since a central line section has length twice the radial function. Thus every allowed target is already an image of a symmetric input. No extension can assign a nonsymmetric input an output without colliding with that symmetric input.

For the additional inverse-continuity statement when \(n\ge3\), the normalized class \(D_K\) is compact. In fact for \(x\in D_K\) and unit \(u\), the homothetic subset \(\tfrac34 x+\tfrac14 D_K\) has relative volume \(4^{-n}\), and the second moment in direction \(u\) there is \(\tfrac9{16}(u\cdot x)^2+\tfrac1{16}\), at most \(4^n\) since the full second moment is one. Thus \(D_K\subset R B^n\) for a dimensional \(R\); the zero mean, variance one and pointwise \((h_D(u)-u\cdot x)(R+u\cdot x)\ge0\) show \(h_D(u)\ge1/R\) for every \(u\). Blaschke compactness and moment continuity give the assertion. Consequently \(F_0(D_K)\) is uniformly bounded above and below by concentric positive-radius balls. If the outputs \(F(K_j)\) converge to a full-dimensional limit, their outer and inner radii are bounded above and below, so (4) implies upper and positive lower uniform singular-value bounds for \(T_j=|\det M_{K_j}|M_{K_j}^{-T}\). Taking determinants gives upper and positive lower bounds for \(\det M_{K_j}\) because \(\det T_j=(\det M_{K_j})^{n-1}\), hence bounds for \(M_{K_j}^{\pm1}\). The centered inputs are therefore precompact with full-dimensional limits, and injectivity identifies every cluster point modulo sign. This shows continuity of the inverse on the quotient image.

*Research-stage source check:* The current campaign index contains other intersection-body comparison, convexity and iteration problems, not AIM §6. Focused exact-title and abstract searches locate the AIM question, the classical covariance, and Haberl’s distinct \(L_p\) analogues, but no matching extension. The proof does not claim the resulting operator is a valuation or a usual sectional integral.
