# An analytic enclosing surface in \(\mathbb R^3\) with a nonanalytic affine-area free boundary

Research draft. Proposed proof, pending independent review.

## 1. Claim and dependencies

**Theorem.** There exist real analytic uniformly convex enclosing surfaces in \(\mathbb R^3\), arbitrarily \(C^2\)-close to the unit sphere, for which the unique affine-area maximizing subbody has a \(C^2\) boundary but its free boundary is **not even a locally real analytic set** on the enclosing surface.

Here \(T\) is the intersection of the maximizing surface with the enclosing surface, \(F\) is the complement of \(T\) on the maximizing surface and the free boundary is \(\partial F\) relative to that surface. This is the formulation after (1.3) and the second question of [Sheng, Trudinger and Wang, final Remark (4)](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=15). By a locally real analytic set we mean locally a common zero set of real analytic functions. In particular the free boundary need not be an analytic submanifold without boundary. This does not exclude containment in analytic curves or describe all regular points: in the chart used below the bad set lies on an analytic curve.

The argument uses three companion proofs:

* [**Near-sphere theorem**](NEAR-SPHERE.md), in hypersurface dimension \(n=2\). Write \(p=1/r\) for a reciprocal radial function, \(h\) for that of the enclosure, and \(R_p=\nabla^2 p+pI\) on \(S^2\). The constraint is \(p\ge h\). For smooth \(h\) in a fixed small \(C^2\) neighborhood of 1, there is a unique maximizer \(p_h\), uniformly \(C^{1,1}\) with uniform positive upper and lower matrix bounds on \(R_{p_h}\). Its reaction \(\mu_p=-D\mathcal A(p)\), with
\[
                  \mathcal A(p)=\int_{S^2} p^{-2}(\det R_p)^{1/4},
\]
  is nonnegative and supported on \(\{p=h\}\). Stationarity (feasibility plus that reaction condition) suffices for global optimality in one common class that includes all these maximizers and smooth functions sufficiently \(C^2\)-close to 1. Under \(C^2\) convergence of smooth obstacles within that neighborhood, maximizers converge uniformly, the matrices \(R_p\) converge strongly in \(L^2\), reactions converge on smooth tests, and convergence of maximizers is smooth on compact patches strictly free for the limiting problem.
* [**Stationary seed**, §2](CLOSED-HIGHER-DIMENSION.md#2-a-stationary-seed-with-a-zero-reaction-patch). This section alone applies also for \(n=2\): it uses the logarithmic radial cutoff with positive-coefficient operator \((\partial_t+2)(\partial_t+4)(\partial_t+n)(\partial_t+n+2)\), and no positive-dimensional rotation axis. It gives a smooth rotationally symmetric surface \(p_*\) arbitrarily \(C^2\)-close to the sphere with nonnegative reaction, zero on a south polar cap. After translating the height, its lower graph on that cap is \(Q(x)=|x|^2/2\), \(x=(x_1,x_2)\).
* [**Planar graph \(C^2\) theorem**](OBSTACLE-REGULARITY.md), including its isothermal-coordinate and logarithmic cancellation estimates in §§4–5. In particular all our maximizing surfaces are \(C^2\). We next prove the uniform matrix estimate needed here; no common modulus of continuity of the full Hessians is presumed.

## 2. Stability of normalized Hessians on a fixed paraboloidal patch

Consider a sequence of such graph patches \(u_j\) in a fixed planar disk \(D\) where
\[
 cI\le H_j=D^2u_j\le CI,\qquad H_j\longrightarrow I\quad\text{in }L^2(D).
\]
Here each is a lower graph of the maximizing surface with the corresponding lower graph obstacle, so satisfies the local equation (1) of [the planar proof](OBSTACLE-REGULARITY.md). We claim on every compact subdisk that
\[
             \frac{H_j}{\sqrt{\det H_j}}\ \longrightarrow\ I
                              \quad\text{uniformly}.                   \tag{1}
\]

Extend \(U_j=\operatorname{cof}H_j\) by \(I\) outside \(D\). Choose the isothermal quasiconformal maps \(\Phi_j\) of the planar proof, normalized by similarities to fix \(0,1,\infty\), and let \(X_j=\Phi_j^{-1}\). They converge locally uniformly to the identity, as do their inverses. Here are details including the needed area control. In complex notation
\[
           |\bar\partial\Phi_j|\le k_j|\partial\Phi_j|,
      \qquad 0\le k_j\le k<1,\qquad k_j\to0\ \text{in measure}.
\]
Indeed the squared singular-value ratio of \(D\Phi_j\) is the eigenvalue ratio of \(U_j\) by the isothermal identity; the complex derivative ratio is the difference of singular values divided by their sum. Normalized quasiconformal compactness gives local uniform subsequential convergence to a normalized homeomorphism. The derivatives are locally bounded in \(L^2\) by the distortion inequality and the area bound on images of compact disks. Thus \(\bar\partial\Phi_j\to0\) in \(L^1_{\rm loc}\) by Cauchy–Schwarz, so every limit is holomorphic and therefore the identity.

In fact \(D\Phi_j\to I\) in \(L^2_{\rm loc}\). For \(v_j=\chi(\Phi_j-z)\) with fixed smooth compact cutoff \(0\le\chi\le1\), use \(\|\partial v_j\|_2=\|\bar\partial v_j\|_2\) by integration by parts and approximation. From the previous inequality
\[
       \|\bar\partial v_j\|_2
        \le k\|\partial v_j\|_2+\|\chi k_j\|_2+o(1),
\]
where the cutoff-derivative terms tend to zero by uniform convergence. Absorption proves the claim. Consequently \(J_{\Phi_j}\to1\) in \(L^1_{\rm loc}\).

Put \(a_j=(\det H_j\circ X_j)^{1/4}\) on \(\Phi_j(D)\). On any compact subdisk of \(D\), eventually inside those images, \(a_j\to1\) in \(L^1\): change variables and use the \(L^1\) Jacobian convergence on a slightly larger compact subdisk and the uniform bounds. The paired equations of the planar proof read
\[
    \nu_j=\Delta a_j\ge0,\qquad \Delta(a_j X_j)=X_j\nu_j .
\]
In particular \(\nu_j\) tends to zero in mass on every compact subdisk, by testing the first identity with a nonnegative cutoff equal to one there.

We detail why this supplies **uniform convergence on the original chart**, not just a statement about tangents. On any fixed disk compact in \(D\), rescale that disk to the unit disk. The measures have small mass there, and \(X_j\) are uniformly bounded there and have a common Hölder exponent by quasiconformality. The proof of (9) in §5 of the planar proof gives a uniform Lipschitz bound for \(X_j\) on the half disk. The estimate uses only the scalar bounds, small mass, a uniform bound on the maps and the Hölder exponent; one can divide all maps by one fixed bound. In the two logarithmic potential decompositions (8) there, the potential terms tend to zero in \(L^1\), by the mass bound and local integrability of the kernel. Thus, in unscaled coordinates, the harmonic parts converge smoothly on smaller disks to \(1\) and \(y\), respectively, by the \(L^1\) convergence of \(a_j\) and \(a_jX_j\). In (10) there, the remaining integral has the factor
\[
          (X_j(z)-X_j(y))\otimes\frac{y-z}{|y-z|^2}
\]
and tends uniformly to zero on the one-third disk by the Lipschitz bound near the diagonal and boundedness away from it. Hence \(F_j=a_jDX_j\), with the continuous representative proved there, converges to \(I\) uniformly on compact subdisks by a finite covering. The identity
\[
  \frac{H_j(X_j(y))}{\sqrt{\det H_j(X_j(y))}}
                  =(\det F_j(y))F_j(y)^{-t}F_j(y)^{-1}
\]
holds everywhere by continuity. Composing with \(\Phi_j\to\mathrm{id}\) proves (1).

## 3. A finite contact segment and a free ring for limiting data

Choose the seed \(p_*\) well inside the near-sphere neighborhood and its common stationarity class. Choose radii \(0<r<R/3\) with \(\overline B_{3R}\) in the horizontal disk of the parabolic cap. Let \(\theta\) be a smooth nonnegative function of \(x_2\), zero exactly for \(|x_2|\le r\), and \(\chi_0\) a smooth nonnegative radial cutoff equal to one on \(B_{2R}\) and supported in \(B_{3R}\). Modify the lower graph of the **enclosure** to
\[
                G_0=Q-\varepsilon\chi_0(x)(x_1^2+\theta(x_2)),        \tag{2}
\]
with \(\varepsilon>0\) sufficiently small, leaving the rest of the seed unchanged. This still defines a smooth uniformly convex body in the neighborhood. The old seed is feasible and stationary for this enlarged enclosure because only directions in the zero-reaction cap changed. Thus \(p_*\) is its maximizer by the common-class uniqueness principle. Write \(h_0\) for the new enclosing reciprocal radius. In \(\overline B_R\) its contact is exactly the segment \(x_1=0,\ |x_2|\le r\), with the closed ring \(R/2\le|x|\le R\) strictly free.

For **any** sequence of smooth enclosing data \(h_j\to h_0\) in \(C^2\), let \(u_j,G_j\) denote the maximizing and enclosing lower graphs in the same chart. We have \(G_j\to G_0\) in \(C^2\), \(u_j\to Q\) in \(C^1\) on \(\overline B_{3R/2}\), smoothly on the free ring, and \(H_j=D^2u_j\to I\) in \(L^2(B_{3R/2})\). To justify the last transfer explicitly, write \(x_j(\omega)\) for the horizontal projection of \(\omega/p_{h_j}(\omega)\) on a slightly larger fixed angular patch, still parabolic for the seed. The maps and their first derivatives converge uniformly to those of the seed by uniform \(C^{1,1}\) bounds and uniform convergence. They are uniformly bi-Lipschitz, shrinking the chart if necessary. In spherical orthonormal frames the second forms obey
\[
 \frac{(D x_j)^t H_j(x_j)D x_j}{\sqrt{1+|\nabla u_j(x_j)|^2}}
          =\frac{R_{p_{h_j}}}{p_{h_j}\sqrt{p_{h_j}^2+|\nabla p_{h_j}|^2}}.
\]
Strong \(L^2\) convergence of the right side therefore gives \(H_j(x_j)\to I\) in \(L^2\) on this angular patch. Changing variables gives the claimed convergence on the fixed horizontal disk. The same identity gives uniform ellipticity. Hence §2 applies.

We deduce a uniform transverse gap on the full inner disk:
\[
                   \partial_{11}(u_j-G_j)\ge\varepsilon
                               \quad\text{on }\overline B_R           \tag{3}
\]
for all sufficiently large \(j\). Indeed every limiting contact point in \(\overline B_R\) lies on the segment in (2), where \(\theta''=0\). At every contact of \(u_j\) therein, touching implies
\[
                (H_j)_{22}\ge \partial_{22}G_j\ge 1-o(1)
\]
uniformly, by compactness. In conjunction with (1) this gives \((\det H_j)^{1/4}\ge1-o(1)\) at contacts; the same holds on the outer circle by smooth convergence on the free ring. In the isothermal coordinates of §2 the positive continuous function \(1/a_j\) is harmonic in the free part by (5) of the planar proof. Apply the maximum principle on each free component in \(\Phi_j(B_R)\): its boundary is contained in the images of the contacts and the outer circle. Thus the same lower bound for \(a_j\) holds throughout. Now (1) gives \((H_j)_{11}\ge1-o(1)\), whereas \(\partial_{11}G_j=1-2\varepsilon+o(1)\) uniformly there. This proves (3). In particular the argument never requires harmonic or smooth convergence across other contact patches of the enclosure.

If the perturbations respect the reflection \(x_1\mapsto-x_1\), uniqueness gives the same symmetry for \(u_j\). By (3), integrating from the axis yields
\[
      (u_j-G_j)(x_1,x_2)\ge (u_j-G_j)(0,x_2)+\varepsilon x_1^2/2.
\]
All contact in \(B_R\) is therefore on the axis. In this chart every contact point is a free-boundary point, since all off-axis points are free.

## 4. Analytic perturbations retaining a positive reaction

Choose a smooth nonnegative reflection-invariant bump \(b\) on the sphere positive at the direction of the center of the contact segment. Take its support in a small angular patch projecting for the seed into \(B_{R/4}\). Raise the reciprocal radius \(h_0\) to \(\widehat h_t=h_0+t b\) for small \(t>0\). This excludes \(p_*\). The maximizer \(\widehat p_t\) satisfies
\[
                           \mu_{\widehat p_t}(b)>0.                   \tag{4}
\]
Otherwise the measure would vanish on \(\{b>0\}\), so \(\widehat p_t\) would be feasible and stationary for \(h_0\), contradicting the common-class uniqueness principle.

For a sequence \(t_j\downarrow0\), approximate each \(\widehat h_{t_j}\) by a real analytic reflection-invariant \(h_j\) so closely in \(C^2\) that \(\mu_{p_{h_j}}(b)>0\) and \(\|h_j-\widehat h_{t_j}\|_{C^2}<t_j\). This is possible by the continuity on tests in §1 and ordinary smooth approximation by spherical polynomials (finite spherical harmonic sums converge with every fixed number of derivatives for smooth data, and one may average with the reflection). Positivity and uniform convexity hold by the \(C^2\) margins. The enclosure is real analytic since \(\omega\mapsto\omega/h_j(\omega)\) is a real analytic embedding.

For all sufficiently large \(j\), the support of \(b\) projects under the maximizing radial graph into \(B_{R/2}\) by convergence to the seed. The reaction there has **no atoms**. In a local angular chart it acts on a test by integrating its derivatives of orders at most two against continuous coefficients, since \(p_{h_j}\) is \(C^2\) and \(R_{p_{h_j}}\) is positive definite. At any point use a nonnegative smooth cutoff equal to one near it and compressed to radius \(s\). Its derivative \(L^1\) norms through order two are uniformly bounded in dimension two. Pairing with smooth coefficients gives a limit zero by integration by parts and shrinking area, hence the same holds for continuous coefficients by uniform approximation. This proves the assertion by positivity, for each fixed \(j\); it uses no uniform Hessian modulus. By (4) and its preservation in the analytic approximations, infinitely many distinct contacts thus occur inside a compact subset of \(B_{R/2}\).

Fix one such large \(j\). By §3, in \(\overline B_R\) the contact set is a compact infinite subset of the axis, disjoint from the outer ring. Let \(s_*\) be the largest accumulation point of its \(x_2\)-parameters. This lies strictly inside \((-R,R)\) and gives a free-boundary point. If the free boundary were locally a real analytic set there, restrict local analytic defining functions to the analytic curve
\[
                         s\longmapsto(0,s,G_j(0,s))
\]
in the translated graph coordinates. Along this curve every defining function vanishes on a sequence of distinct contact parameters tending to \(s_*\), hence identically on a neighborhood by the one-variable identity theorem. The free boundary would then contain a whole open segment of this curve about \(s_*\). All its parameters would be accumulation points, contradicting maximality of \(s_*\). The same argument excludes an analytic set in ambient space or in the horizontal chart. This proves the theorem. \(\square\)
