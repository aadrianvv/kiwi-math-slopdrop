# Harmonic measure equal to visual angle: planar classification and examples in every dimension

*December 18, 2026. Proof independently checked; exact first-priority attribution remains provisional.*

## 1. Source, statements, and conventions

The [KTH TOPS December 2006 problem sheet](https://www.math.kth.se/math/TOPS/problem/P0612.html) asks for a classification of the smooth planar convex domains (in the bounded setting of its harmonic-measure convention) where harmonic measure from one interior point \(P\) is exactly visual angle from a distinct interior point \(Q\), and asks whether an analogous three-dimensional convex example exists. It explicitly marks these as Questions 3(a) and 3(b), unsolved on that sheet, and asks for the planar finite-atomic harmonic-measure extension in Question 4. The [archive page](https://www.math.kth.se/math/TOPS/problem/) lists H. S. Shapiro as contact; we do not infer individual authorship. Searches by the wording and through harmonic quadrature and geometric harmonic measure did not locate a later answer to these exact questions.

For a Jordan domain the visual angle of a boundary arc is the normalized length of its radial image on the circle centered at \(Q\); it is the unsigned angle, without multiplicity. A precise version for a general bounded simply connected domain uses its prime-end circle: for an open arc \(I\) of that circle, take the normalized length of the radial projection about \(Q\) of all landing points of \(I\). Here a landing point is a radial boundary value of a Riemann map. We prove the classification for this prime-end reading, which agrees with the geometric arc condition on Jordan domains. In the resulting domains the radial projection of the whole boundary is a homeomorphism, so the ambiguity disappears. We do not interpret a condition only on actual topological boundary arcs of an arbitrary non-Jordan continuum, which might have too few such arcs to determine a measure.

**Planar theorem.** Let \(D\) be bounded and simply connected, \(Q,P_1,\ldots,P_m\in D\), and \(c_j\) be real. Let \(f:\mathbb D\to D\) be conformal with \(f(0)=Q\), and put \(a_j=f^{-1}(P_j)\). The visual-angle law of \(Q\) on every prime-end arc equals \(\sum_j c_j\omega_D^{P_j}\) if and only if
\[
\sum_j c_j=1,\qquad
f(z)=Q+Cz\prod_j (1-\overline{a_j}z)^{-2c_j},\quad C\ne0,\qquad
\sum_j c_j\frac{1-|a_j|^2}{|e^{it}-a_j|^2}\ge0\quad(t\in\mathbb R).
\tag{1}
\]
All powers use the analytic logarithm zero at \(z=0\). Conversely parameters satisfying (1) automatically give a univalent map onto a bounded starlike Jordan domain, with the stated points. In the one-pole case it is smooth convex exactly when \(0\le |a_1|\le 2-\sqrt3\); \(P_1\ne Q\) means \(|a_1|>0\). This describes the full planar convex family, not only a family of examples.

**Higher-dimensional theorem.** For every \(d\ge2\) and all sufficiently small \(P\in\mathbb R^d\) there is a strongly convex domain, real analytic on its boundary, for which harmonic measure from \(P\) agrees on every Borel boundary set with normalized solid angle from \(0\). If \(P\ne0\) it is not a ball. Near the unit ball the radial graph is uniquely specified by its mean radius \(1\), depends real analytically on \(P\), and is rotation equivariant. More generally for any fixed finite vector \((c_j)\) with \(\sum_j c_j=1\), the same normalized local construction works with \(\sum_j c_j\omega^{P_j}\) for all \((P_j)\) sufficiently small. No global classification in \(d\ge3\) is asserted.

## 2. From the planar angle identity to a rational Herglotz function

Translate \(Q\) to zero. For each open arc \(I\subset\partial\mathbb D\), write \(A_I\) for the set of directions of all radial boundary values \(f^*(\zeta)\) with \(\zeta\in I\) where the radial limit exists. The radial-value set and value map are Borel (one may test the radial Cauchy criterion on rational radii), so an angular image is analytic and Lebesgue measurable. Each limit is a nonzero boundary point; an interior limit would contradict the continuity of \(f^{-1}\). Every accessible boundary point occurs as one of the radial values of \(f\), by the classical accessibility/Lindelöf theorem for Riemann maps; see [Curtis T. McMullen, *Complex Dynamics and Renormalization*, §6.1, Corollary 6.4](https://abel.math.harvard.edu/~ctm/papers/home/text/papers/real/book.pdf#page=90) for the equivalent exterior formulation, or invert at the normalization point to apply it here. In particular the first exit of every radial ray about \(0\) gives at least one such radial limit in that direction.

Under the angle identity, images \(A_I,A_J\) of any two disjoint arcs with separated closures have null intersection. Indeed put both inside a common arc and subdivide it into the two arcs and the complementary arcs; the union of the angular images, up to finitely many directions from subdivision endpoints, is the image of the whole arc. The sum of their lengths agrees with that length by finite additivity of the harmonic-measure combination; equality of union length and sum implies all pairwise overlaps are null. Also by taking arcs exhausting the circle except for one endpoint, all directions except possibly that endpoint's direction are seen. Hence \(\sum c_j=1\).

This forces \(D\) to be starlike about \(0\), even before any boundary smoothness is known. If a ray has a point of \(D\) beyond its first exit, the initial radial component's endpoint and the upper endpoint of a later component are two distinct accessible boundary points on that ray. Both are radial values of \(f\), at distinct prime-end angles. Countably many pairs of separated arcs cover every pair of distinct angles, so the exceptional set of non-star-shaped directions is contained in a countable union of the null overlaps just proved. If there were any such direction \(\theta_0\), choose radii \(q<s\) with \(q\theta_0\notin D\) and \(s\theta_0\in D\). The outer circle arc at radius \(s\) around \(\theta_0\) lies in \(D\); an inner circle of radius \(r<q\) lies in \(D\) as well, for sufficiently small \(r>0\). Choose a nonexceptional direction on either side of \(\theta_0\) inside the outer arc. The radial sides joining the two circle arcs stay in \(D\). Their Jordan loop in \(D\) encloses \(q\theta_0\), contradicting simple connectedness.

Set \(H(z)=zf'(z)/f(z)\), including \(H(0)=1\). It has positive real part. For completeness, \(g_\eta(z)=f^{-1}((1-\eta)f(z))\) maps the disk to itself and fixes \(0\), so \(|g_\eta(z)|\le|z|\). At a fixed \(z\ne0\),
\(g_\eta(z)=z-\eta f(z)/f'(z)+O(\eta^2)\). Taking the first variation of the squared modulus yields \(\Re(f(z)/(zf'(z)))\ge0\), hence \(\Re H\ge0\), and the strong minimum principle gives strictness. Let \(\mu\) be its Herglotz probability measure on the unit circle:
\[
H(z)=\int \frac{1+\bar\zeta z}{1-\bar\zeta z}\,d\mu(\zeta),\qquad
f(z)=Cz\exp\left[-2\int\log(1-\bar\zeta z)\,d\mu(\zeta)\right].
\tag{2}
\]
The second formula follows by analytic integration from \(0\).

Here all radial values exist and the angular distribution on arcs really is \(\mu\), without any regularity assumption on the original boundary. In fact boundedness of \(f\) bounds the real logarithmic integral in (2) from above along \(z=r\xi\), \(r\ge1/2\), and \(-\log|1-r\bar\zeta\xi|\ge-\log2\). Fatou shows \(\int-\log|1-\bar\zeta\xi|\,d\mu(\zeta)<\infty\) for every \(\xi\), excluding every atom. The inequality
\[
|1-rw|^2=(1-r)^2+r|1-w|^2\ge r|1-w|^2,\quad |w|=1
\]
gives dominated radial convergence of the real logarithms at each \(\xi\). The imaginary logarithms have absolute value at most \(\pi/2\), converge at every \(\zeta\ne\xi\), and their boundary integrals are continuous in \(\xi\) by dominated convergence and absence of atoms. Thus the boundary argument of \(f(e^{it})\) has a continuous lift \(\alpha(t)\), given by the limit of the lifts \(\alpha_r(t)\) from (2). Since \(\alpha_r'(t)=\Re H(re^{it})>0\), the limiting lift is nondecreasing and \(\alpha(t+2\pi)=\alpha(t)+2\pi\). For every interval of length at most \(2\pi\),
\[
\frac{\alpha(b)-\alpha(a)}{2\pi}
=\lim_{r\uparrow1}\int_a^b \Re H(re^{it})\frac{dt}{2\pi}
=\mu\bigl((a,b)\bigr).
\]
The last equality uses weak Poisson convergence and atomless endpoints. This difference is exactly normalized length of the angular image, by continuity and monotonicity. The assumed angle identity therefore gives \(d\mu(t)=\sum_j c_j P_{a_j}(e^{it})\,dt/(2\pi)\). The analytic Herglotz function with that real part and value \(1\) at zero is \(\sum_j c_j(1+\overline{a_j}z)/(1-\overline{a_j}z)\). Integrating yields (1).

Conversely, for the explicit formula (1), \(H=\sum_j c_j(1+\overline{a_j}z)/(1-\overline{a_j}z)\) has positive real part inside, by its nonnegative boundary real part and \(H(0)=1\). On each interior circle the argument of \(f(z)-Q\) increases strictly by \(2\pi\); the image is a radial Jordan curve. The argument principle gives injectivity and starlikeness of its filled image, and exhaustion gives those properties for the disk. The same holds on the outer circle: the nonnegative real-analytic boundary real part has no interval of zeros and the argument is still strictly increasing. The formula extends holomorphically beyond the circle and supplies the claimed Jordan boundary. Its argument derivative is exactly the weighted Poisson kernel, which proves the measure identity.

For the one-pole case write \(w=\bar a z\), \(r=|a|\). The derivative on the closed disk is nonzero, and the signed turning speed of the boundary tangent is
\[
\Re\!\left(1+\frac{zf''(z)}{f'(z)}\right)
=\Re\!\frac{1+4w+w^2}{1-w^2}
=\frac{(1-r^2)(1+r^2+4r\cos(\arg w))}{|1-w^2|^2},\qquad |z|=1 .
\]
The \(r=0\) case is the circle. For \(r>0\), nonnegative curvature of this regular simple curve is equivalent to convexity. Its exact condition is \(1+r^2-4r\ge0\), hence \(r\le2-\sqrt3\), endpoint included.

## 3. A local higher-dimensional solution by the Dirichlet-to-Neumann map

Write \(\sigma\) for normalized surface measure on \(S^{d-1}\). Let \(u\) have small \(C^{2,\alpha}\) norm, \(0<\alpha<1\), and set \(\Omega_u=\{r\theta:0\le r<1+u(\theta)\}\). Use the Green function \(G_u(P,x)=\Phi_P(x)-v_{u,P}(x)\), normalized by \(-\Delta\Phi_P=|S^{d-1}|\delta_P\), where
\[
\Phi_P(x)=\frac{|x-P|^{2-d}}{d-2}\quad(d>2),\qquad
\Phi_P(x)=-\log|x-P|\quad(d=2).
\]
Here \(v_{u,P}\) is harmonic in \(\Omega_u\) and has boundary value \(\Phi_P\). The pulled-back harmonic-measure density on \(S^{d-1}\), relative to \(\sigma\), is
\[
B(u,P)(\theta)=
-\partial_{\nu_u}G_u(P,(1+u(\theta))\theta)\,J_u(\theta),\qquad
J_u=(1+u)^{d-1}\left(1+\frac{|\nabla_S u|^2}{(1+u)^2}\right)^{1/2}.
\]
This is exactly the usual Poisson-kernel formula with the normalization of \(\Phi\). The visual law about \(0\) is the pushforward of \(\sigma\) under \(\theta\mapsto(1+u(\theta))\theta\). Thus solve \(F(u,\mathbf P)=\sum_j c_j B(u,P_j)-1=0\). Its target is the mean-zero space \(C^{1,\alpha}_0(S^{d-1})\) because each \(B\) integrates to \(1\). Impose the mean-zero condition on \(u\) in \(C^{2,\alpha}(S^{d-1})\) as the scale normalization.

The map \(F\) is real analytic between these Hölder spaces in a neighborhood of \((0,\mathbf 0)\). To see this without assuming a shape-differentiability theorem, use \(T_u(x)=(1+\chi(|x|)u(x/|x|))x\), where \(\chi\) is smooth, zero on a fixed ball about \(0\) and one near the unit sphere. For small \(u\), \(T_u\) is a \(C^{2,\alpha}\) diffeomorphism from the ball, by strict radial monotonicity, onto \(\Omega_u\). Pulling back \(\Delta\) gives a nondivergence operator \(L_u\) whose second- and first-order coefficients depend analytically in the operator norm \(C^{2,\alpha}(\overline B)\to C^{0,\alpha}(\overline B)\): the formulas use multiplication and inversion of \(DT_u\), and \(D^2T_u\). The map \((L_0,\mathrm{tr})\) to \(C^{0,\alpha}(\overline B)\times C^{2,\alpha}(S^{d-1})\) is the Schauder Dirichlet isomorphism. Its inverse continues analytically for small \(u\), by a Neumann series. The imposed boundary value \(\Phi_P(T_u(\theta))\) is analytic in \((u,P)\) as a \(C^{2,\alpha}\) function, by the power or logarithm of the squared distance, uniformly separated from zero. Consequently \(v_{u,P}\circ T_u\) is analytic in \(C^{2,\alpha}\). The boundary normal, the Jacobian, and taking the transformed first derivative preserve analyticity into \(C^{1,\alpha}\); this proves the assertion.

Let \(\Lambda\) be the ordinary unit-ball Dirichlet-to-Neumann map. At \(u=0,P=0\) the harmonic term \(v\) is constant. Under \(u=\varepsilon \varphi\), the first material variation of \(v\) is therefore the harmonic extension of \(-\varphi\): the boundary derivative is \(\Phi'_0(1)\varphi=-\varphi\), and \(L'_0\) annihilates constants. This gives normal derivative variation \(-\Lambda\varphi\), with no other term since the baseline gradient vanishes. At the outer graph point the radial fundamental normal derivative varies as \(\Phi_0''(1)\varphi=(d-1)\varphi\); the first variation of the unit normal is tangential, so it contributes zero. On the other hand \(J'_0=(d-1)\varphi\), which cancels that fundamental term exactly. Hence
\[
D_uB(0,0)\varphi=-\Lambda\varphi,\qquad D_u F(0,\mathbf0)=-\Lambda
\]
using \(\sum c_j=1\). The map \(\Lambda:C^{2,\alpha}_0\to C^{1,\alpha}_0\) is an isomorphism: solve the harmonic Neumann problem on the unit ball with the prescribed mean-zero data by Schauder theory and subtract the mean of the trace. Injectivity follows from Neumann uniqueness up to constants. The real-analytic implicit function theorem gives the unique local \(u(\mathbf P)\).

Strong convexity follows from \(C^2\) smallness: each tangent plane is strictly supporting. For nearby distinct parameters this follows from uniformly negative second derivative of the tangent-plane height along short spherical geodesics (at the sphere it is strictly negative in a fixed neighborhood); for separated parameters it follows from the compact strict gap for the sphere. In particular the positive radial graph encloses a strongly convex body. The boundary is real analytic as a function of \(\theta\) as well. Rotation invariance and local uniqueness imply
\[
u(R\mathbf P)(\theta)=u(\mathbf P)(R^{-1}\theta)\quad(R\in O(d))
\]
after shrinking the parameter neighborhood if necessary, since the operator norms of all rotations on the Hölder space are uniformly bounded. Fix \(\mathbf P,\theta_0\); near any reference point on the sphere one can use an analytic local section \(R\) of \(R\mapsto R\theta_0\). The map \(u(\mathbf P)(R\theta_0)=u(R^{-1}\mathbf P)(\theta_0)\) is real analytic in the rotation parameters by the Banach-space analytic dependence and continuous point evaluation. This proves analytic regularity in every boundary chart.

Finally a ball cannot give the single-pole nontrivial examples. Suppose it has center \(C_0\) and radius \(R\), with \(0\) in its interior. If \(C_0=0\), the constant visual density equals the Poisson density only for \(P=0\) (test the coordinate functions). Otherwise write \(C_0=cR e\), \(0<c<1\), and use the boundary \(x=C_0+R\theta\), \(t=\theta\cdot e\). Visual density with respect to surface area is proportional to \(x\cdot\theta/|x|^d\), by the radial projection Jacobian. Equality with the ball's Poisson density first forces \(P-C_0=bR e\), since \(|x-P|\) must be fixed when \(\theta\cdot e\) is fixed (reflection across the axis suffices in dimension \(2\)). Here \(|b|<1\). After cancelling the constants the equality reads
\[
\frac{1-b^2}{(1+b^2-2bt)^{d/2}}
=\frac{1+ct}{(1+c^2+2ct)^{d/2}}\quad(-1\le t\le1).
\]
Squaring and clearing denominators makes it a polynomial identity. At \(t=-1/c\) the right numerator contributes a zero and the other side equals \((1-b^2)^2(c^2-1)^d\ne0\), a contradiction. Taking \(P\ne0\) small in dimension \(3\) answers the posed existence question.
