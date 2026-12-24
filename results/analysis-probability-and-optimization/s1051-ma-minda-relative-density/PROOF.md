# Ma–Minda relative density: a necessary convexity theorem, and exact symmetric classification

Proposed proof, 18 December 2026. [Ma–Minda, Pondicherry ICGFT 2006 problem, printed p. 274](https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf#page=2), ask for a geometric characterization of the domains \(\Omega\subseteq\mathbb D\) on which \(\log\mu_\Omega\), \(\mu_\Omega=\lambda_\Omega/\lambda_{\mathbb D}\), is convex along every \(\Omega\)-hyperbolic geodesic in its intrinsic arclength. Use curvature \(-1\) for both Poincaré metrics; neither the ratio nor convexity changes under the common normalization. This note gives a necessary condition on every domain, a sufficient geometric class, and a complete classification in the class with continuous one-parameter Möbius symmetry. It is not a full arbitrary-domain characterization.

**Theorem.**
1. Intrinsic geodesic convexity of \(u=\log\mu_\Omega\) forces \(\Omega\) to be ambiently hyperbolically convex in \(\mathbb D\), in particular simply connected. The intrinsic slope bound \(|\nabla_\Omega u|\le1\) underlying this conclusion is sharp as a global bound. Ambient hyperbolic convexity is not sufficient, even for relatively compact, real-analytic, strictly hyperbolically convex domains.
2. Every \(\Omega\) whose image under each disk automorphism is Euclidean convex has the intrinsic log-convexity. In particular the interior of any intersection of horodisks has it whenever nonempty.
3. Among connected domains invariant under a nontrivial continuous one-parameter group of disk automorphisms, the proper domains with the log-convexity are exactly hyperbolic disks, horodisks, and symmetric constant-distance neighborhoods of complete hyperbolic geodesics. The whole disk also qualifies.

## 1. The slope obstruction and its established geometric consequence

Let \(f:\mathbb D\to\Omega\) be a universal covering with any chosen center. Its local isometry gives
\[
 v(z):=u(f(z))=\log\frac{1-|f(z)|^2}{(1-|z|^2)|f'(z)|}.
 \tag{1}
\]
Every geodesic ray from zero maps to a locally geodesic curve in \(\Omega\); the convexity assumption applies on small segments and hence makes \(v\) convex on the whole ray. This remains true even if the original condition is only tested on globally minimizing segments, since all sufficiently small segments are minimizing.

Suppose some unit directional derivative of \(v\) at zero is greater than one. It is at least \(1+\epsilon\) for the directions of a nontrivial closed angular interval. With \(t=\log((1+r)/(1-r))\), convexity then gives \(v(re^{i\theta})\ge v(0)+(1+\epsilon)t\) there, uniformly in \(\theta\). Since \(1-|f|^2\le1\), (1) implies \(|f'(re^{i\theta})|\le C(1-r)^\epsilon\) uniformly on that interval. Integrating radially shows uniform convergence of \(f(re^{i\theta})\) to a continuous boundary trace there; integrating tangentially and passing to the limit makes the trace constant. Subtract this constant and apply local Schwarz reflection across the circular arc. The identity theorem would make \(f\) constant, a contradiction.

All centers are allowed, so \(|\nabla_\Omega u|\le1\). To interpret this, [Kim–Sugawa 2005, Theorem 2(ii), pp. 46–48](https://doi.org/10.1016/j.jmaa.2004.12.008) states that \(|\partial_{\mathbb D}(1/\mu_\Omega)|\le1\) is equivalent to ambient hyperbolic convexity, without a simple-connectivity hypothesis on \(\Omega\). Their \(\partial_{\mathbb D}\) is \(\partial/\lambda_{\mathbb D}^{(-4)}\). The complex derivative of a real function has modulus one half its Euclidean gradient, and \(\lambda_{\mathbb D}^{(-1)}=2\lambda_{\mathbb D}^{(-4)}\). Therefore their quantity is exactly
\[
 |\nabla_{\mathbb D}(e^{-u})|=e^{-u}|\nabla_{\mathbb D}u|=|\nabla_\Omega u|
\]
in our curvature normalization. The new step here is the slope inference from convexity along **intrinsic** geodesics; Kim–Sugawa's separate sufficient concavity conditions in Theorem 3 concern other functions and **ambient** geodesics. The global slope bound is attained in the limit along a radius of any hyperbolic disk, by the formula below.

## 2. A sufficient geometric class

At a fixed center, move its image to zero by a disk automorphism (the ratio in (1) is invariant), and write \(P_f=f''/f'\). At zero, the Christoffel symbols of the disk metric vanish. In (1), the two terms involving \(|f|^2\) and \(|z|^2\) have combined Hessian \(2(1-|f'(0)|^2)I\) there. The remaining harmonic term \(-\log|f'|\) has tracefree Hessian eigenvalues \(\pm |P_f'(0)|\). Thus the exact local condition is
\[
 |P_f'(0)|\le 2(1-|f'(0)|^2).
 \tag{2}
\]

If every automorphic image of \(\Omega\) is Euclidean convex, then \(\Omega\) is simply connected and \(f\) is univalent. For \(|a|<1\), let \(F_a=(f-a)/(1-\bar a f)\). The classical criterion \(\Re(1+zP_{F_a})>0\) for Euclidean convex images and the Carathéodory coefficient bound give \(|P'_{F_a}(0)|\le2\). Direct differentiation, using \(f(0)=0\), gives
\[
 P'_{F_a}(0)=P_f'(0)+2\bar a f''(0)+2\bar a^2 f'(0)^2.
\]
Average the two quantities for \(a,-a\); the average still has modulus at most \(2\), and the linear term cancels. Let \(|a|\uparrow1\) with phase chosen to align the constant and quadratic terms. This is (2), at every center. Disk automorphisms send horodisks to Euclidean disks tangent to the unit circle, so any intersection as stated has the required Euclidean convexity in every chart.

## 3. All continuously symmetric domains

Use the usual trichotomy of one-parameter automorphism groups. A nontrivial elliptic group is conjugate to disk rotations, a parabolic one to horizontal translations in the upper half-plane, and a hyperbolic one to positive real dilations there. The necessary ambient convexity from §1 removes punctured disks and all annuli in the elliptic case. For a disk, after recentering take \(f(z)=\rho z\), \(0<\rho<1\). In intrinsic polar coordinates \(t\ge0\), the pulled-back \(u\) is
\[
 -\log\rho+\log(\cosh^2(t/2)-\rho^2\sinh^2(t/2)).
\]
It is of the form constant \(+\log(A+B\cosh t)\) with \(A,B>0\). Its radial derivatives satisfy \(u'\ge0,\ u''>0\), with \(u'\to1\). The tangential Hessian eigenvalue is \(\coth t\,u'\), so it is convex.

For horizontal translations in the upper half-plane the domain is \(a<\Im z<b\), \(0\le a<b\le\infty\). If \(b=\infty\), use \(t=\log(y-a)\), where \(y=\Im z\). The intrinsic metric is \(dt^2+e^{-2t}dx^2\) and \(u=\log(1+a e^{-t})\) has \(u''\ge0\) and tangential Hessian \(-u'\ge0\). This is the horodisk or the whole half-plane. If \(b<\infty\), put \(k=\pi/(b-a),\ \psi=k(y-a),\ t=\log\tan(\psi/2)\). The intrinsic metric is \(dt^2+k^2\cosh^2t\,dx^2\) and \(u=\log(k y/\sin\psi)\). The tangential Hessian is \(u'\tanh t\), but \(u'(0)=1/(k(a+b)/2)>0\). For negative \(t\) close to zero this Hessian is negative.

For positive real dilations in the upper half-plane the domain is an open sector \(\alpha<\arg z<\beta\), with \(0\le\alpha<\beta\le\pi\). In logarithmic coordinates \(x+i\theta\) put \(k=\pi/(\beta-\alpha),\ \psi=k(\theta-\alpha)\) and again \(t=\log\tan(\psi/2)\). Intrinsically the metric is \(dt^2+k^2\cosh^2t\,dx^2\), with
\[
 u=\log(k\sin\theta/\sin\psi).
\]
The tangential Hessian condition \(u'\tanh t\ge0\) forces \(u'(0)=0\), equivalently \(\alpha+\beta=\pi\). This is exactly a symmetric tube around the imaginary-axis geodesic, since \(\sinh d(z,i\mathbb R_+)=|\cot\theta|\). Conversely put \(\phi=\psi-\pi/2\); then \(\theta=\pi/2+\phi/k,\ \sin\phi=\tanh t\), and
\[
 u=\log k+\log\cos(\phi/k)-\log\cos\phi.
\]
Its \(t\)-derivative is \(\sin\phi-\cos\phi\,\tan(\phi/k)/k\), with the sign of \(t\) (or zero) since \(k\ge1\). Its second derivative is
\[
 \cos^2\phi\left[1+\frac1k\tan\phi\,\tan(\phi/k)
                   -\frac1{k^2}(1+\tan^2(\phi/k))\right]\ge0.
\]
The bracket is nonnegative because \(\tan\phi\,\tan(\phi/k)\ge\tan^2(\phi/k)\). Both Hessian directions are thus nonnegative.

A proper ambient hyperbolic half-plane is conjugate to the nonsymmetric first quadrant, so it fails strictly at some interior point. This failure persists on strictly convex analytic relatively compact examples: in the Klein disk put that half-plane at \(\{x_1>0,\ |x|<1\}\), and exhaust it by the analytic, strictly convex domains \(\{|x|^2+\eta/x_1<1-\eta,\ x_1>0\}\), \(\eta\downarrow0\). Their closures are compact in the half-disk; strict Hessian of the defining convex function gives strictly convex smooth levels, and Klein straight segments are ambient hyperbolic geodesics. Transform back to the Poincaré disk and apply Carathéodory kernel convergence of the normalized conformal maps, which gives convergence of their jets at the failing test center. The strict violation of (2) therefore persists on the approximants. This demonstrates why necessary ambient convexity cannot answer the full question.

**Priority:** Kim–Sugawa Theorems 2–3 already establish ambient convexity criteria for the relative density and different ambient-geodesic concavity sufficient tests. Ma–Minda's same-volume paper concerns polar coordinates of ambiently convex domains. Neither is a statement of the intrinsic slope obstruction or this one-parameter classification. Searches under relative hyperbolic density and the exact 2006 question found no matching later theorem.
