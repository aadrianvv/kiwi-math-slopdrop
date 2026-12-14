# Twice continuous differentiability at the affine-area obstacle in ambient dimension three

Research draft. Proposed proof, pending independent review.

## 1. Statement and prior results

**Theorem.** Let \(K\subset\mathbb R^3\) be a convex body with uniformly convex \(C^\infty\) boundary. Every closed convex surface maximizing affine area in \(K\) is \(C^2\), including across the boundary of contact with \(\partial K\).

This is the first question in [Sheng, Trudinger and Wang (STW), *Enclosed convex hypersurfaces with maximal affine area*, Math. Z. 252 (2006), 497–510](https://doi.org/10.1007/s00209-005-0862-1), [final Remark (4), manuscript p. 15](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=15), **in their dimension \(n=2\)** (surface dimension, not ambient dimension). The admissible region includes its boundary as in their contact-set formulation. There is no symmetry assumption. This is not the second question, concerning analyticity of the contact boundary, nor a claim in higher dimensions. Uniqueness is not needed.

STW supply the basic \(C^{1,1}\) regularity and two-sided ellipticity used below. A precedent for the last step is [Caffarelli and Friedman, *The obstacle problem for the biharmonic operator* (1979), §6, especially Lemmas 6.2–6.3 and Theorem 6.4](https://numdam.org/item/ASNSP_1979_4_6_1_151_0.pdf#page=20). For the linear planar problem one can separate the additive trace-free part of the Hessian from its trace. Here we prove continuity of a **multiplicatively normalized Hessian** by passing to isothermal coordinates and cancelling planar logarithmic potentials. The scalar factor is then forced on the support of the obstacle reaction.

Here is the local result. Matrix contraction is denoted by a colon, and inequalities between matrices are in the quadratic-form order.

**Local theorem.** In an open set \(\Omega\subset\mathbb R^2\), suppose
\[
 g\in C^{1,1}_{\rm loc},\qquad g\ge G\in C^2,\qquad
 0<c I\le H=D^2g\le C I\quad\text{a.e. locally}
\]
with bounds allowed to depend on compact subsets. Set
\[
 U=\operatorname{cof}H,\qquad w=(\det H)^{-3/4},\qquad T=\{g=G\}.
\]
If
\[
 -\partial_i\partial_j(w U^{ij})=\tau\ge0,\qquad
 \operatorname{supp}\tau\subseteq T,                                      \tag{1}
\]
in distributions, then \(g\in C^2(\Omega)\). Summation over repeated indices is understood. The positive distribution is a locally finite measure.

## 2. Reduction of the surface theorem

Use a local lower graph \(g\) over a tangent plane at contact, with \(G\) the lower graph of the container. By [STW, Theorems 1.1 and 3.1, and the proof of Theorem 3.1](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=11), \(g\) is \(C^{1,1}\), and at free points tending to the contact boundary there are uniform positive lower and finite upper Hessian bounds. More precisely the latter proof gives \(C_1 I\le D^2u_\delta\le C_2 I\) at the rescaled free points with constants independent of their distance \(\delta\) from the boundary of the free part, and the quadratic rescaling leaves the Hessian unchanged. The bounds pass to a fixed nearby graph chart: in either chart the slopes are bounded and the Hessian divided by the graph area factor represents the second fundamental form. At contact points where \(g\) is twice differentiable, \(H\ge D^2 G\) by touching, giving the other needed lower bound. Away from contact the surface is smooth and locally uniformly convex by STW, Corollary 4.3 and Proposition 2.1 (strict convexity and free affine maximality). The interior of the contact region is immediate.

In a sufficiently small contact chart and for \(\varphi\in C^\infty_c\), \(\varphi\ge0\), replace \(g\) by \(g+s\varphi\) for small \(s>0\). This stays convex by the lower Hessian bound and moves into the body. Indeed the chart projects into the interior of the projection of the body, the upper graph has positive separation on the compact support, and the modified lower graph is convex on the entire projection by local convexity and agreement outside the chart. The upper graph stays fixed. For support in \(\{g>G\}\) both signs are admissible for sufficiently small \(s\). The graph integrand for affine area is \((\det H)^{1/4}\) (STW (1.1)), so differentiation under the integral gives
\[
 \frac14\int w\, U:D^2\varphi\le 0,
\]
with equality for free support. This is precisely (1). It remains to prove the local theorem.

## 3. Passing from the adjoint inequality to energy regularity

The cofactor \(U\) is symmetric, bounded, uniformly elliptic locally and divergence-free in distributions, directly by commutation of third derivatives in dimension two. Write \(L=-U:D^2\) on a disk \(D\Subset\Omega\). On \(W^{2,2}(D)\), \(Lf=-\operatorname{div}(U\nabla f)\) by approximation. We first show
\[
 w\in W^{1,2}_{\rm loc},\qquad
 \int U\nabla w\cdot\nabla\varphi=\int\varphi\,d\tau.                    \tag{2}
\]
In particular we do not assume energy regularity of the adjoint solution.

For \(h\in L^2(D)\) the zero-Dirichlet weak solution of \(Lf=h\) belongs to \(W^{2,2}(D)\). Here is the planar Cordes argument. Put \(\gamma=\operatorname{tr}U/|U|_F^2\), with Frobenius norm. Then
\[
 |I-\gamma U|_F^2=2-\frac{(\operatorname{tr}U)^2}{|U|_F^2}\le 1-\delta
\]
for a uniform \(\delta>0\) by the two positive eigenvalue bounds. The iteration
\[
 -\Delta f_{\rm new}=\gamma h+(\gamma U-I):D^2 f_{\rm old},\qquad
 f_{\rm new}|_{\partial D}=0
\]
is a contraction in the Hessian norm on \(W^{2,2}\cap W^{1,2}_0(D)\), by the Dirichlet Laplacian estimate \(\|D^2 f\|_2\le\|\Delta f\|_2\) on a disk. This last inequality follows by integration by parts for smooth zero-trace functions (the difference of the squared norms is the integral of curvature times \((\partial_\nu f)^2\) on the circle), then density; we use the usual \(L^2\) Dirichlet solvability on disks. The fixed point solves the strong and hence the weak equation; uniqueness follows by ellipticity.

For \(\chi\in C^\infty_c(D)\), let \(u_t\) be the zero-Dirichlet weak solution
\[
 u_t+tLu_t=\chi w,\qquad t>0.
\]
Truncation gives \(\|u_t\|_\infty\le\|\chi w\|_\infty\), and the preceding argument applies with \(h=(\chi w-u_t)/t\). We may test (1) with \(\chi u_t\): compactly supported smooth approximation in \(W^{2,2}\) also converges uniformly in two dimensions. Thus
\[
\begin{aligned}
 c'\|\nabla u_t\|_2^2+t\|Lu_t\|_2^2
 &\le\int\chi w Lu_t\\
 &=\int\chi u_t\,d\tau
    +\int w\big(u_t U:D^2\chi+2 U\nabla\chi\cdot\nabla u_t\big)\\
 &\le C'+C'\|\nabla u_t\|_2.
\end{aligned}
\]
Consequently \(u_t\) is bounded in \(W^{1,2}\) and tends to \(\chi w\) in \(L^2\) as \(t\downarrow0\). Weak compactness gives the asserted energy regularity. The identity in (2) now follows by integrating once using divergence-freeness, first with smooth approximations to \(w\).

## 4. Isothermal coordinates

On a smaller disk extend the coefficient \(U\) by \(I\) outside the disk. Use the planar isothermal-coordinate theorem for measurable uniformly elliptic symmetric conductivities: there is an orientation-preserving quasiconformal homeomorphism \(\Phi\) of the plane, fixing infinity, with
\[
 \frac{D\Phi\, U\,D\Phi^t}{J_\Phi}=\sqrt{\det U}\,I\quad\text{a.e.}        \tag{3}
\]
See [Astala, Lassas and Päivärinta, Lemma 3.1](https://arxiv.org/pdf/math/0401410). We use the standard facts on planar quasiconformal maps: the inverse and chain rules a.e., the area formula and preservation of null sets both ways, bounded pullback in Dirichlet energy, local Hölder regularity, and compactness of normalized whole-plane maps of bounded distortion. See [Astala, Iwaniec and Martin, *Elliptic Partial Differential Equations and Quasiconformal Mappings in the Plane*](https://press.princeton.edu/books/hardcover/9780691137773/elliptic-partial-differential-equations-and-quasiconformal-mappings).

In the image of the disk, write \(y=\Phi(x)\), \(X=\Phi^{-1}\), and
\[
 a=(\det H\circ X)^{1/4},\qquad V=1/a.
\]
Both are bounded above and bounded away from zero and belong locally to \(W^{1,2}\), by (2) and \(w\circ X=a^{-3}\). As \(\det U=\det H\), (3) transforms \(U\) to \(a^2 I\). Equivalently
\[
 \frac{H(X)}{a^2}=J_X(DX)^{-t}(DX)^{-1}                              \tag{4}
\]
a.e., using \(U=(\det H)H^{-1}\). The original coordinate functions are \(U\)-harmonic by divergence-freeness. Transforming their equations and (2), and using \(a^2\nabla(a^{-3})=3\nabla V\), gives
\[
 \operatorname{div}(a^2\nabla X_i)=0,\qquad -3\Delta V=\Phi_\#\tau,      \tag{5}
\]
where the measure is restricted to the coordinate patch. For (2) the pullback of a smooth compactly supported test is continuous and \(W^{1,2}\); compactly supported smooth approximations converge uniformly and in energy by mollification, so the measure pairing is justified.

Choose the superharmonic representative of \(V\). Its a.e. bounds hold everywhere by the mean limit. Its reciprocal \(a\) is bounded positive subharmonic by the mean inequality and convexity of the decreasing reciprocal function. Both functions have vanishing mean absolute deviation from their value at **every** point as the disk shrinks, by semicontinuity and the mean limit. Their positive Riesz measures \(-\Delta V,\ \mu=\Delta a\) have no atoms, since logarithmic potentials with a positive atom are unbounded there. We obtain the useful paired equations
\[
                  \Delta a=\mu,\qquad \Delta(aX_i)=X_i\,\mu.          \tag{6}
\]
Indeed for smooth compactly supported \(\psi\), test \(\Delta a\) against \(X_i\psi\) by the same continuous energy approximation. Subtracting this pairing from \(\langle\Delta(aX_i),\psi\rangle\) gives
\(-\int a^2\nabla X_i\cdot\nabla(\psi/a)=0\) by (5). This last test needs only energy approximation.

## 5. Logarithmic cancellation and the normalized derivative

We now prove from (6) that \(X\) is locally Lipschitz and that
\[
                        F=a\,DX                                      \tag{7}
\]
has a continuous, everywhere invertible representative. Importantly, continuity of \(a\) has **not** been assumed.

Center a small disk at an arbitrary point \(y_0\), rescale it to the unit disk \(B_1\), and replace \(X\) by
\[
 Y(y)=\frac{X(y_0+\rho y)-X(y_0)}{m_\rho},
 \qquad m_\rho=\max_{|y|\le1}|X(y_0+\rho y)-X(y_0)|.
\]
Use \(a,\mu\) for the rescaled scalar and its Laplacian. We have \(|Y|\le1\) on \(B_1\) and (6) holds with \(Y\) in place of \(X\); \(\mu(B_1)\) is the original mass on \(B_\rho(y_0)\), with no factor in dimension two. Thus we may take it as small as necessary, since there is no atom. In what follows the bounds on \(a\), the distortion bound, and the fixed interior radii are the only parameters for the estimates once this mass is sufficiently small.

On \(B_{3/4}\), restricting the integrals to \(B_{3/4}\), write
\[
 \begin{split}
 a(y)&=A(y)+\frac1{2\pi}\int \log |y-z|\,d\mu(z),\\
 a(y)Y(y)&=B(y)+\frac1{2\pi}\int \log |y-z|\,Y(z)\,d\mu(z).
 \end{split}                                                       \tag{8}
\]
The harmonic functions \(A,B\) have uniformly bounded \(C^1\) norms on \(B_{2/3}\) by their \(L^1\) bounds, since the logarithmic kernel is uniformly locally integrable. These identities hold pointwise: take disk means in the distributional identities, using the mean limits on the left, and that the disk means of the logarithm decrease to its value as the radius goes to zero. The scalar formula gives finiteness of the absolute log integral at each interior point, and boundedness of \(Y\) then suffices for the vector formula.

Take \(u,v\in B_R\), \(R=2/3\), \(d=|u-v|>0\), \(r=\min(|u-z|,|v-z|)\), and let \(p_z\) be the nearer of \(u,v\). Subtract (8) at the two points and cancel the scalar difference times \(Y(v)\). This gives
\[
\begin{aligned}
 a(u)(Y(u)-Y(v))
 &= B(u)-B(v)-Y(v)(A(u)-A(v))\\
 &\quad+\frac1{2\pi}\int\log\frac{|u-z|}{|v-z|}\,(Y(z)-Y(v))\,d\mu(z).
\end{aligned}
\]
Where \(p_z=u\), replace \(Y(z)-Y(v)\) by \(Y(z)-Y(u)+Y(u)-Y(v)\). The log ratio there is nonpositive. Moving the last difference to the left therefore **increases** its scalar coefficient. Consequently
\[
 c_0 |Y(u)-Y(v)|\le C_0 d+
 \frac1{2\pi}\int\log(1+d/r)\,|Y(z)-Y(p_z)|\,d\mu(z),                 \tag{9}
\]
where \(c_0>0\) is a lower bound for \(a\).

Choose a Hölder exponent \(0<\eta<1\) from quasiconformality. For \(\epsilon>0\) use
\[
 D_\epsilon(s)=s^\eta\max(s,\epsilon)^{1-\eta},\quad
 \delta=R-\max(|u|,|v|),\qquad
 M_\epsilon=\sup_{u\ne v\in B_R}
 \frac{\delta|Y(u)-Y(v)|}{D_\epsilon(d)} .
\]
For each fixed \(\epsilon\) the supremum is finite by local Hölder continuity; its initial bound need not be uniform. If \(r<\delta/2\), then \(z\in B_R\) and the difference inside (9) is at most \(2M_\epsilon D_\epsilon(r)/\delta\). Moreover
\[
 D_\epsilon(r)\log(1+d/r)\le C_\eta D_\epsilon(d):
\]
for \(r\le d\) the ratio of the \(D_\epsilon\)'s is at most \((r/d)^\eta\), and for \(r\ge d\) it is at most \(r/d\). When \(r\ge\delta/2\), use the difference bound 2 and \(\log(1+d/r)\le2d/\delta\). Multiplying (9) by \(\delta/D_\epsilon(d)\) and taking the supremum gives
\[
 M_\epsilon\le C_1+C_2\mu(B_1)M_\epsilon.
\]
For sufficiently small mass this absorbs, and \(\epsilon\downarrow0\) proves a uniform Lipschitz bound on \(B_{1/2}\).

Differentiate (8) distributionally and cancel \(Y\otimes\nabla a\), obtaining a.e.
\[
 a\,DY=DB-Y\otimes\nabla A+
 \frac1{2\pi}\int (Y(z)-Y(y))\otimes\frac{y-z}{|y-z|^2}\,d\mu(z).       \tag{10}
\]
Here \(DY\) has entries \(\partial_jY_i\). Differentiation is legitimate since the first derivative kernel is locally integrable against planar Lebesgue measure, so Fubini applies. On \(B_{1/3}\) the integral on the right is continuous: its integrand is uniformly bounded by the Lipschitz estimate near the diagonal and by separation elsewhere, and the exceptional point for convergence has zero mass. This proves continuity in (7), using continuous representatives that agree a.e. and hence everywhere on overlaps.

To rule out singular values of \(F\) at exceptional points, fix \(y_0\) and use the preceding normalizations on disks of radii \(\rho_j\downarrow0\), with subscripts \(j\) on the rescaled objects. The \(Y_j\) are whole-plane quasiconformal maps of uniformly bounded distortion, fixing zero and infinity, with some point of the unit circle going to the unit circle. By compactness (or rotations normalizing that point and image to 1) a subsequence converges locally uniformly to a quasiconformal homeomorphism \(Y_\infty\). The mean property gives
\[
 a_j\longrightarrow a_0=a(y_0)>0\quad\text{in } L^1(B_1),\qquad
 \mu_j(B_1)\longrightarrow0.
\]
The log integrals tend to zero in \(L^1(B_{3/4})\); thus \(A_j,B_j\) converge there in \(L^1\), hence smoothly on interior disks, to \(a_0,a_0 Y_\infty\). In particular \(Y_\infty\) is harmonic there. At zero the integral in (10) is \(O(\mu_j(B_1))\) by the **uniform normalized** Lipschitz bound. Since the rescaling identity for (7) holds for the continuous representatives, (10) yields
\[
 \frac{\rho_j}{m_{\rho_j}}F(y_0)\ \longrightarrow\ a_0 DY_\infty(0).    \tag{11}
\]
The derivative on the right is invertible. For clarity, a singular derivative of a harmonic orientation-preserving quasiconformal homeomorphism would vanish by the distortion inequality \(|DY_\infty|_F^2\le C J_{Y_\infty}\), which holds everywhere here by continuity. Its first nonzero homogeneous term at zero would be \(b z^k+e\bar z^k\) in complex notation, \(k\ge2\). Rescaling the same distortion inequality gives \(|b|>|e|\); hence the leading term does not vanish on the unit circle and gives winding number \(k\) on small circles. That contradicts local degree one. This also proves positivity of the determinant on the right of (11). A scalar multiple of a singular matrix could not have this limit, so \(\det F(y_0)>0\).

It follows that \(X\) and \(\Phi\) are locally bi-Lipschitz: \(DX=F/a\) and its matrix inverse are locally essentially bounded, and quasiconformal inversion gives the corresponding a.e. derivative bound for \(\Phi\). The local \(W^{1,\infty}\) bounds yield local Lipschitz representatives, necessarily the given continuous maps.

## 6. Continuity across the contact set

Put
\[
 M=(\det F)F^{-t}F^{-1}.
\]
It is a continuous positive definite matrix field of determinant one. The scalar in \(F=aDX\) cancels from this expression. By (4),
\[
 H(x)=a(\Phi(x))^2 M(\Phi(x))                                       \tag{12}
\]
a.e. Use the right side as the pointwise representative. It has mean absolute deviation tending to zero about its value at **each** point: this holds for \(a\), and passes through a locally bi-Lipschitz change of variables by ball containment and bounded Jacobians.

In fact \(\nabla g\) is differentiable everywhere with derivative (12). For the rescalings
\[
 \frac{\nabla g(x+r z)-\nabla g(x)}r
\]
on the unit disk, the Lipschitz bounds are uniform and the weak derivatives converge in \(L^1\) to \(H(x)\). Every uniform subsequential limit therefore equals \(H(x)z\), by the value at zero. This proves the assertion, and integration gives the corresponding quadratic expansion for \(g\).

At any nonisolated point \(x\) of \(T\), the matrix \(H(x)-D^2G(x)\) is positive semidefinite by touching and singular because a positive definite difference would isolate the point by the quadratic expansion. Accordingly, with \(y=\Phi(x)\),
\[
 a(y)^2=\lambda_{\max}\left(M(y)^{-1/2}D^2G(x)M(y)^{-1/2}\right).      \tag{13}
\]
The right side is continuous on this set. In particular \(V=1/a\) is continuous relative to the support of \(\nu=-\Delta V\): by (5) the support lies in \(\Phi(T)\), and a point isolated in this latter set cannot be in the support of the atomless measure \(\nu\).

For completeness, the continuity principle for this potential can be seen directly. Near a point \(y_0\in\operatorname{supp}\nu\), write \(V\) as a harmonic function plus the logarithmic potential with kernel \((2\pi)^{-1}\log(1/|y-z|)\) of \(\nu\) restricted to a closed disk about \(y_0\) inside the chart. The identity holds pointwise by mean limits. For \(y\to y_0\) let \(y_*\) be a nearest point of the restricted support, so \(y_*\to y_0\). Then \(|y_*-z|\le2|y-z|\) on the support. Over \(B_\delta(y_0)\) the potential at \(y\) exceeds that at \(y_*\) by at most \((\log 2)/(2\pi)\) times the mass there. On the complement the difference tends to zero for fixed \(\delta\), as does the harmonic difference. Since \(V(y_*)\to V(y_0)\), letting \(\delta\downarrow0\) gives \(\limsup V(y)\le V(y_0)\) by absence of atoms. The opposite bound is lower semicontinuity. Off the support \(V\) is harmonic.

Thus \(a\) is continuous everywhere in the chart, so (12) is continuous. This proves the local theorem and hence the claimed \(C^2\) regularity of the maximizing surface. \(\square\)
