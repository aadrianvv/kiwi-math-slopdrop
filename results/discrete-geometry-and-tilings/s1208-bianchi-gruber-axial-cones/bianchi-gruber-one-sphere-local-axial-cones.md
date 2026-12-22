# The Bianchi–Gruber one-sphere problem locally, with no boundary regularity assumption

Research draft, 18 December 2026. Write \(B\) for the unit Euclidean ball in \(\mathbb R^d\), \(d\ge3\), and fix \(R>1\). A visual cone at \(p\notin K\) is the solid cone of rays from \(p\) meeting \(K\). It is axially symmetric if reflection in a line through \(p\) preserves it, with the reflection acting as minus the identity on the orthogonal complement of the line.

**Theorem.** For each \(R>1\) and \(d\ge3\) there is \(\delta_{d,R}>0\) such that if a convex body \(K\) is within \(\delta_{d,R}\) of \(B\) in Hausdorff distance and its visual cone is axially symmetric at every \(p\in RS^{d-1}\), then \(K\) is an ellipsoid. Conversely all ellipsoids strictly inside that sphere have the property. No symmetry, boundary regularity, choice of center or moment normalization of \(K\) is assumed. The ellipsoid conclusion allows translations. This is not a claim of uniformity as \(R\downarrow1\) or \(R\to\infty\), or of a theorem for bodies far from the ball or for arbitrary surrounding surfaces.

This is the Hausdorff-local one-sphere branch of [Bianchi–Gruber (1987), Conjecture 2, pp. 344–345](https://people.dimai.unifi.it/bianchi/lavori/bianchi_gruber_characterization_ellipsoids.pdf#page=1). Their exact cone condition is the axis-angle-bisector condition restated by [Morales-Amaya–Mondragón–Jerónimo-Castro, arXiv:2401.03983v2, p. 2](https://arxiv.org/pdf/2401.03983v2#page=2); true ellipsoidal cones or the pole hypotheses in that paper are strictly stronger data. The [Ódor–Gruber 1999 theorem](https://doi.org/10.1007/s000130050414) for \(C^4_+\) bodies uses all sufficiently close exterior points, not every point of one sphere. Our separate distant-viewpoint proof also does not cover one sphere. Focused searches found no exact Hausdorff-local result for that sphere. We do **not** apply an affine transformation to the observation condition, which is Euclidean and is not assumed affine invariant.

## 1. Fixed ellipsoid fits the low harmonics

Use the support function on \(S^{d-1}\); Hausdorff distance is its uniform distance. Let \(P_{\le2}\) be orthogonal projection on the spherical harmonics of degrees 0, 1 and 2, with normalized spherical probability measure. The map
\[
(b,Q)\longmapsto P_{\le2}\big[b\cdot w+(w^TQw)^{1/2}\big]
\]
for \(Q\) positive definite is locally invertible at \((0,I)\): its differential is \(b\cdot w+\tfrac12 w^T\,dQ\,w\), an isomorphism onto the indicated subspace. Fit \(K\) to the unique nearby ellipsoid \(E\) whose support has the same \(P_{\le2}\). Then
\[
g=h_K-h_E,\quad P_{\le2}g=0,\quad \delta=\|g\|_\infty .
\tag{1}
\]
Both \(E\) and \(K\) remain uniformly close to \(B\); every estimate below is locally uniform for \(E\) in this finite-dimensional family. We keep the observer sphere fixed.

For any unit \(w\), a support maximizer of \(K\) at \(w\) is within \(O(\sqrt{\delta})\) of that of \(E\). Indeed write \(E=b+A B\), \(A=Q^{1/2}\), \(x_E(w)=b+A A^Tw/|A^Tw|\). For \(z=b+Az_0\in E\), \(|z_0|\le1\),
\[
w\cdot(x_E(w)-z)=|A^Tw|(1-\langle A^Tw/|A^Tw|,z_0\rangle)
\ge c\,|x_E(w)-z|^2 .
\]
Move a support maximizer of \(K\) by at most \(\delta\) into \(E\); its supporting deficit is at most \(2\delta\). This gives the claimed estimate. Along any great circle the derivative a.e. of its Lipschitz restricted support is the tangential evaluation of a support maximizer. This follows by taking limits of maximizers in the support difference quotients. Applying the estimate along great circles yields
\[
\operatorname{Lip}(g)\le C\sqrt{\delta}.
\tag{2}
\]
In particular this does not require differentiation of the boundary of \(K\).

## 2. Shadow derivatives and an exact linear diagnostic

Write \(p=Ru\), \(|u|=1\). Choose the inward unit axial vector \(a_E(u)\) of the elliptic cone that \(E\) presents at \(p\). It is smooth jointly in \(u,E\) near the sphere. To see this explicitly, the tangent cone of \(E=b+A B\) has boundary quadratic form
\[
\big((p-b)^TQ^{-1}z\big)^2
-\big((p-b)^TQ^{-1}(p-b)-1\big)\,z^TQ^{-1}z=0
\]
in directions \(z\) from the apex. It has one simple positive eigenvalue and \(d-1\) negative ones, and the inward sign of the positive eigenvector varies smoothly from \(-u\) at \(E=B\). Write \(a=a_E(u)\), and work in \(a^\perp\) with the height-one shadow
\[
L_K(u)=\left\{\,\frac{P_{a^\perp}(x-p)}{a\cdot(x-p)}:x\in K\,\right\}.
\]
The denominators are bounded below uniformly since at the ball their minimum is \(R-1>0\). For \(v\in S^{d-1}\cap a^\perp\), its support \(s_K(u,v)\) is the unique root near \(s_E(u,v)\) of
\[
h_K(v-sa)=(v-sa)\cdot p ,
\tag{3}
\]
using homogeneous supports. In fact the equation expresses the exact support inequality for the shadow, and its left side minus right side is strictly decreasing at uniform rate by the lower bound on \(a\cdot(x-p)\). The base \(L_E\) is a smooth, uniformly nondegenerate centered ellipse in this plane, its axis reflection acting as \(y\mapsto-y\).

Set \(m(u,v)=(v-s_E a)/|v-s_E a|\), and
\[
d_E(u,v)=\frac{|v-s_Ea|}{a\cdot(x_E(m(u,v))-p)}>0 .
\]
Both are smooth in the observation data and \(E\). The monotonicity in (3), evaluated at \(s_E\), first gives \(|s_K-s_E|\le C|g(m(u,v))|\). Linearizing the smooth ellipsoid term of (3) and using (2) for the shifted normalized argument of the homogeneous \(g\) gives the pointwise relation
\[
s_K(u,v)-s_E(u,v)
=d_E(u,v)g(m(u,v))+O\big(\sqrt{\delta}\,|g(m(u,v))|\big).
\tag{4}
\]
For completeness, the ellipsoid residual is \(O(|s_K-s_E|^2)\) by its smoothness. The homogeneous \(g\) changes by at most \(C\sqrt\delta\,|s_K-s_E|\) in this compact range, using (2) and \(\|g\|_\infty=\delta\). Both are bounded by the error displayed in (4).

The cone of \(K\) has a unique possible inward axial direction if it has any. Its spherical centroid vector \(\int_{\text{directions of cone}}\omega\,d\sigma(\omega)\) is fixed by the reflection and nonzero because the cone lies in an open hemisphere. In these height-one coordinates it is uniformly aligned within \(O(\delta)\) of \(a\): (4) gives Hausdorff distance \(O(\delta)\) of \(L_K,L_E\), and the centered ellipse \(L_E\) contains a fixed small ball and is bounded. Thus \(L_K\) lies between \((1-O(\delta))L_E\) and \((1+O(\delta))L_E\). The bounded smooth spherical chart \(y\mapsto(a+y)/|a+y|\) has symmetric-difference measure \(O(\delta)\) on the two shadows, and the base centroid has magnitude bounded below. This proves the alignment claim. Write the true inward direction as \((a+c)/\sqrt{1+|c|^2}\), \(c=c(u)\in a^\perp\), with \(|c|\le C\delta\). This centroid description also makes the choice measurable.

The axial reflection then acts on height-one coordinates by
\[
y\longmapsto -y+2c+2(c\cdot y)y+O(|c|^2)
\tag{5}
\]
uniformly on the shadow. This follows by applying \(2\,\mathrm{proj}_{a+c}-I\) to \(a+y\); its \(a\)-component is \(1+2c\cdot y+O(|c|^2)\), by which one divides. Let \(Y_E(u,v)\) be the unique support point of the shadow ellipse at \(v\), and define \(M_E(u)c\) as the function \(v\mapsto c\cdot[v+s_E(u,v)Y_E(u,v)]\). Maximizing (5) in direction \(v\) with the reflection-invariant shadow \(L_K\) gives
\[
s_K(u,v)-s_K(u,-v)=2(M_E(u)c)(v)+O(\sqrt{\delta}|c|).
\tag{6}
\]
Here the unperturbed maximizer of \(-v\cdot y\) in \(L_K\), and any maximizer of the reflected expression, have unperturbed support deficit \(O(\delta+|c|)=O(\delta)\) relative to \(L_E\). Moving them into \(L_E\) by \(O(\delta)\) and using the same strong-exposure bound for ellipses as in §1 puts both within \(O(\sqrt\delta)\) of \(Y_E(u,-v)=-Y_E(u,v)\). Substitute that point in the quadratic-in-\(y\) term of (5), upper and lower, which proves (6).

Let \(d\mu_E(u,v)\) denote uniform \(u\) and then uniform \(v\) on the unit sphere of \(a_E(u)^\perp\). Define
\[
{\cal O}_E g(u,v)=d_E(u,v)g(m(u,v))-d_E(u,-v)g(m(u,-v)).
\]
Write \({\cal P}_E\) for the fiberwise \(L^2_v\) orthogonal projection onto the range of \(M_E(u)\); that range has dimension \(d-1\) and a uniformly invertible Gram matrix on \(a^\perp\). Indeed at \(E=B\), \(Y_E=s_E v\), so \(M_E(u)c=(1+s_E^2)c\cdot v\); compactness and smooth dependence give uniform invertibility nearby. The projections have smooth uniformly bounded finite-rank kernels on each \(v\)-sphere. Put \({\cal L}_E=(I-{\cal P}_E){\cal O}_E\).

The point-evaluation pullbacks \(g\mapsto g(m(u,\pm v))\) are uniformly bounded from spherical \(L^2\) to \(L^2(d\mu_E)\). Explicitly the change of variables is
\[
(u,v)\longleftrightarrow (u,w),\qquad Ru\cdot w=h_E(w),
\tag{7}
\]
where \(w=m(u,v)\), with inverse \(v=P_{a^\perp}w/|P_{a^\perp}w|\). Equation (3) for the fixed ellipsoid verifies the inverse and its nonzero denominator. At fixed \(w\), write
\[
u=\tau_E(w)w+\sqrt{1-\tau_E(w)^2}\,\xi,\qquad
 \tau_E(w)=h_E(w)/R,\quad \xi\in S^{d-1}\cap w^\perp.
\tag{8}
\]
These are smooth coordinates on compact sphere bundles, with smooth densities varying smoothly with \(E\) and uniformly bounded above and below near the ball. Thus integrating (7)–(8) in \(\xi\) gives the pullback bound. Equations (4), (6) and the uniform Gram lower bound, applied at fixed \(u\) and then integrated, give
\[
\|c\|_{L^2_u}\le C\|g\|_2,\qquad
\|{\cal L}_Eg\|_{L^2(d\mu_E)}\le C\sqrt{\delta}\,\|g\|_2.
\tag{9}
\]
To see the absorption explicitly, the odd part of (4) differs from \({\cal O}_E g\) by \(L^2\) norm at most \(C\sqrt{\delta}\|g\|_2\). The remainder of (6) has norm at most \(C\sqrt{\delta}\|c\|_2\). Since \(\|M_Ec\|_2\gtrsim\|c\|_2\), moving this last remainder to the left gives the first inequality; use \(I-{\cal P}_E\) for the second.

## 3. Uniform coercivity: stability of the paired-latitude operators

We show that \(Q_E={\cal L}_E^*{\cal L}_E\), acting on the fixed spherical \(L^2\) of \(g\), tends to \(Q_B\) in operator norm as \(E\to B\). In the decompositions below, smooth densities include all factors from (7)–(8). Sphere bundle charts may be identified smoothly for nearby axes by the shortest rotation taking one close unit axis to the other; only such local identifications are used.

In the square norm of \({\cal O}_E g\), the diagonal parts are multiplication by smooth densities on \(w\), obtained by integrating weights in (8). They converge uniformly. The remaining cross term defines a bounded self-adjoint operator \(A_E\): its bilinear form is
\[
\int d_E(u,v)d_E(u,-v)\,f(m(u,v))\,g(m(u,-v))\,d\mu_E(u,v).
\tag{10}
\]
It is symmetric by \(v\mapsto-v\), and its kernel measure is nonnegative with uniformly bounded row and column masses by (8). Conditional on \(w=m(u,v)\), its output point is \(w'=R_{a_E(u)}w\) with \(u\) of the form (8); here \(R_a=2aa^T-I\). Indeed \(s_E(u,v)=s_E(u,-v)\), so \(R_a\) exchanges \(m(u,v),m(u,-v)\). At \(B\), let \(\epsilon=1/R\), \(q=\sqrt{1-\epsilon^2}\). The conditional output is exactly
\[
w'=t w+\sqrt{1-t^2}\xi,\qquad t=2\epsilon^2-1\in(-1,1).
\tag{11}
\]
Thus \(A_E\to A_B\) strongly (uniform convergence on continuous test functions from (8), then density and the uniform norm bound).

For operator-norm control, square the paired transition. Conditional on a starting \(w\), choose the first latitude variable \(\xi\) and then the second relative to the first output \(w_1\); write the final output \(w_2\). At \(B\) the map from these two latitude spheres to \(w_2\) is a submersion whenever \(w_2\notin\operatorname{span}(w,w_1)\). Indeed the second variation provides the tangent space \(w_2^\perp\cap w_1^\perp\) of dimension \(d-2\), and varying \(w_1\) along \(w^\perp\cap w_1^\perp\) provides a remaining component from differentiating \(w_1\cdot w_2=t\), unless \(w_2\) lies in that span. The vanishing condition on the second latitude sphere is just two antipodal choices of its transverse direction (the direction of the projection of \(w\), and its negative); neighborhoods of angular radius \(\eta\) there have measure \(O_d(\eta^{d-2})\), uniformly in \(w,\xi\). Use a smooth cutoff excluding such neighborhoods with a slightly smaller interior cutoff. For \(E\) close, identify the second latitude fiber with its base fiber by a smooth near-identity rotation taking \(w_1(B)\) to \(w_1(E)\), so the same cutoff in the parameter variables is available. The original weights remain uniformly bounded.

The discarded part has row mass \(O_d(\eta^{d-2})\); its column mass is bounded uniformly because it is dominated by the full nonnegative composition kernel of \(A_E^2\), which is symmetric and has uniformly bounded row mass. The Schur bound for this measure kernel gives discarded \(L^2\) operator norm \(O_d(\eta^{(d-2)/2})\) (constants can depend on \(R\)). On the retained compact parameter set the submersion persists uniformly for \(E\) sufficiently close, and the output-pair pushforward has a continuous density converging uniformly to its \(E=B\) density. In detail, choose finitely many product-coordinate patches with a smooth partition of unity on the retained support. In each patch select \(d-1\) fiber variables with invertible Jacobian onto the output coordinates, retain the other fiber variables as parameters, and use the inverse function theorem for this change with the starting \(w\) and \(E\) as additional parameters. Charts can be shrunk so the change is injective there uniformly in the parameters. The smooth cutoffs have compact support within the patches, so the resulting density is obtained by integrating a smooth cutoff times the inverse Jacobian over the remaining variables, and has uniform convergence. This is also the usual local proof of smooth pushforward under a submersion. Schur and then \(\eta\downarrow0\) show \(\|A_E^2-A_B^2\|\to0\); the same argument at \(B\) shows \(A_B^2\) is compact. Finally for any finite-rank orthogonal projection \(P\),
\[
\|A_E(I-P)\|^2=\|(I-P)A_E^2(I-P)\|.
\]
Take \(P\) with arbitrarily small compact tail at \(B\), use norm convergence of the squares for the tails, and strong convergence on \(P\)'s finite-dimensional range for the other part. This proves \(\|A_E-A_B\|\to0\) and compactness of \(A_B\).

The squared norm of \({\cal P}_E{\cal O}_E g\) defines a further self-adjoint operator on spherical \(L^2\). Its form is given by the smooth finite-rank fiber kernel of \({\cal P}_E\) applied to \(v,v'\) at one \(u\), with the two \({\cal O}_E\) factors. Expanding the four terms and changing the signs of \(v,v'\) as needed expresses it as a bounded smooth signed weight on the pair \((m(u,v),m(u,v'))\). Its absolute weight is dominated by a constant times the symmetric positive pair measure from independent \(v,v'\) at the same \(u\), which has bounded row and column masses by (7)–(8). Conditional on the first normal \(w\), the transition is first to a latitude of \(u\) given by (8), then to the normal \(w'=m(u,v')\). At \(B\) the two correlations are both \(\epsilon\), since \(u\cdot w=u\cdot w'=\epsilon\). The same rank argument proves a submersion except \(w'\in\operatorname{span}(w,u)\), again two antipodal points on the second transverse sphere. Apply the same regular-cutoff argument directly without squaring, dominating the discarded part by that positive pair kernel. It follows that this correction converges in norm to its compact counterpart at \(B\). This proves the claimed operator-norm stability of \(Q_E\). The proof only used two-latitude submersions at the round base and bounded Schur tails; no smoothness of \(K\) enters.

## 4. All spherical harmonics and conclusion

At \(B\) the coefficient \(d_B(u,v)\) is a fixed positive constant and \(m(u,\pm v)=\epsilon u\pm qv\) for \(u\perp v\), while \({\cal P}_B\) removes precisely the degree-one functions of \(v\). Rotation invariance of \(Q_B\) makes it scalar on each spherical harmonic degree. Its kernel includes degrees 0, 1, 2: constants subtract to zero, and the differences of a linear form and a quadratic form are linear in \(v\). On every higher odd degree \(\ell\) choose a homogeneous transverse harmonic \(H_\ell(x_1,\dots,x_{d-1})\) and take \(u=e_d\). The difference on that equator is \(2q^\ell H_\ell(v)\), not removed. On every even degree \(\ell\ge4\), instead take the ambient harmonic polynomial \(x_d H_{\ell-1}(x_1,\dots,x_{d-1})\). Its difference is \(2\epsilon q^{\ell-1}H_{\ell-1}(v)\), also not removed. Such transverse harmonics exist even for \(d=3\) (real parts of powers of \(x_1+ix_2\)). These polynomial data vary continuously in the observer and so yield a strictly positive squared norm, not just a pointwise violation at a measure-zero observer. Irreducibility of each harmonic space gives a positive eigenvalue on every degree \(\ell\ge3\).

By the diagonal and compactness arguments of §3 at \(B\), \(Q_B=2d_B^2 I+\) a compact operator. Thus those positive higher eigenvalues are bounded away from zero, not merely individually positive. Equivalently
\[
\|{\cal L}_B f\|^2\ge b_{d,R}\|f\|_2^2\quad(P_{\le2}f=0),
\]
with \(b_{d,R}>0\). Operator-norm convergence keeps half this lower bound for \(Q_E\) at all \(E\) sufficiently close. Applying it to (1) and (9) forces \(g=0\) once the initial Hausdorff displacement is sufficiently small. The conclusion is \(K=E\). For the converse, the Lorentz-signature cone form of §2 is orthogonally diagonalizable for each exterior viewpoint of any ellipsoid; reflection in the distinguished axis preserves either nappe.