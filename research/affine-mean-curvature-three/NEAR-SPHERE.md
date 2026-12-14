# A local uniqueness principle for enclosed affine-area maximizers near a sphere

Research draft. Proposed proof, pending independent review. This is a near-sphere statement, not an assertion of uniqueness in arbitrary containers.

## 1. Statement and coordinates

Fix hypersurface dimension \(n\ge2\), put \(\alpha=1/(n+2)\), and let \(S^n\subset\mathbb R^{n+1}\) have its round metric. For a body containing zero in its interior write \(p=1/r\) for the reciprocal radial function; equivalently \(p\) is the support function of the polar. Let
\[
 R_p=\nabla^2_{S^n}p+pI,\qquad
 \mathcal A(p)=\int_{S^n}p^{-n}(\det R_p)^\alpha\,d\omega.             \tag{1}
\]
Here \(I\) denotes the metric in an orthonormal frame. For positive \(C^{1,1}\) functions with \(R_p\) uniformly positive definite a.e., these are convex bodies and (1) is their affine surface area. Indeed the one-homogeneous extension is convex by the Hessian criterion, hence is a support function; the positive lower bound on \(p\) ensures the polar construction. For the parametrization \(\omega/p(\omega)\), putting \(s^2=p^2+|\nabla p|^2\), the first form has determinant \(s^2 p^{-2n-2}\) and the outward second form is \(R_p/(ps)\). The formula follows by integrating Gauss curvature to power \(\alpha\) against surface area. These computations hold at a.e. second differentiability point in the stated regularity.

If the container has reciprocal radial function \(h\), the constraint is \(p\ge h\). Say that \(p\) is stationary for \(h\) if it is feasible and
\[
                \mu_p=-D\mathcal A(p)
\]
as a distribution on smooth variations is a nonnegative measure supported on \(\{p=h\}\). The derivative in this notation is that of (1), using \(R_{\phi}\) for the matrix increment under a scalar variation \(\phi\).

**Theorem.** For smooth containers with \(h\) sufficiently close to \(1\) in \(C^2(S^n)\), the affine-area maximizing subbody is unique. Its \(p\) is \(C^{1,1}\), with \(R_p\) bounded above and below by fixed positive multiples of \(I\). It is stationary, and the measures \(\mu_p\) vary continuously on smooth tests under \(C^2\) changes of \(h\) in this neighborhood.

More precisely, fix sufficiently wide positive bounds \(aI\le R_p\le bI\) and \(a\le p\le b\) with \(0<a<1<b\). There is \(\delta>0\) such that among all functions satisfying these bounds and
\[
               \|p-1\|_\infty+\|R_p-I\|_2<\delta,                     \tag{2}
\]
at most one is stationary for any given obstacle. The bounds and neighborhood can be chosen so **every** maximizing subbody in the theorem belongs to this common class. Thus a member of this class stationary for another nearby smooth container is its global maximizer as well.

We use the classical affine isoperimetric inequality, upper semicontinuity of affine surface area, and the following graph results:

* [Sheng, Trudinger and Wang (STW), *Enclosed convex hypersurfaces with maximal affine area*](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf), especially Lemmas 2.2, 2.3 and 3.2.
* [Trudinger and Wang (TW), *The affine Plateau problem*](https://arxiv.org/pdf/math/0405541), §§2, 4 and 6, particularly the Schauder estimate in Theorem 4.2.
* Caffarelli's localization and interior \(C^1\) regularity for the Monge–Ampère equation; see STW, Lemma 2.1 and the consequence just following, and [De Philippis and Figalli, §2.4](https://arxiv.org/pdf/1310.6167#page=15).

We give the uniform ellipticity argument in detail because \(C^2\) proximity of the obstacles gives no bound on their higher derivatives, and the maximizing surfaces need not admit uniform \(C^2\) moduli. We will not assume continuity of their Hessians, either.

## 2. Uniform graph setup

Consider any sequence of smooth containers with \(h_j\to1\) in \(C^2\). A maximizer exists by compactness and upper semicontinuity. Their maximal areas converge to that of the unit sphere, by comparison with inner balls and the affine isoperimetric inequality for the upper bound. The same inequality forces the volumes of the maximizing bodies to tend to that of the unit ball. Since they lie inside balls of radii tending to one, they converge in Hausdorff distance to the ball (alternatively take a converging subsequence and use volume). All choices of maximizers have this property. In particular eventually they contain zero in their interior.

In fixed small lower graph charts, after rotations, the graph heights \(u_j\) of the maximizing bodies converge uniformly on compact subcharts to the spherical graph. All their subgradients converge there uniformly to the spherical gradient, by convexity and difference quotients. The obstacles \(G_j\) converge in \(C^2\) to the same graph, and \(u_j\ge G_j\). These statements also hold for varying rotations by the same ball bounds and convergence of \(h_j\). Charts can be taken on concentric disks, shrinking by fixed factors as needed below. The vertical distance to the upper graph is bounded below on them. On compact subsets of the free part \(\{u_j>G_j\}\), the graph is affine maximal in the local variational sense of [TW, §2](https://arxiv.org/pdf/math/0405541#page=8): an improving convex modification with compact support would still improve by concavity after small interpolation, now respecting both obstacle and upper graph. Local convexity of the replacement gives convexity on the whole projection since it agrees with the previous graph outside the patch.

We first have on smaller charts the uniform bound on the Monge–Ampère measure
\[
                          \lambda[u_j]\le C\,dx.                       \tag{3}
\]
For the a.e. density this is [STW, Lemma 3.2](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=9). Use horizontal sections with fixed cutting height slightly above the pole, whose projected domains contain a fixed disk and stay in a strictly larger fixed disk inside the chart by spherical convergence. The graph minus the cutting height vanishes on the boundary. Slopes and depths are bounded and the smaller chart has fixed clearance; the estimate (3.12) in the proof uses only these controls and dimension. The singular part vanishes by the upwards replacement in TW, Lemma 2.3: if nonzero, on some ball the total mass strictly exceeds the integral of its a.e. density plus one. Solve with that latter density and the same boundary graph on the ball. The new solution exceeds the old somewhere, since otherwise its subgradient image contains the old interior subgradients, contradicting the mass inequality. Taking the maximum on the ball and retaining the old graph outside is convex and strictly improves graph affine area, since the density strictly increases on the raised open set. Small interpolation preserves improvement and stays inside the vertical interval. This proves (3). Here we use the standard Aleksandrov density formula, Dirichlet solvability on a ball, and weak continuity of the Monge–Ampère measure as in TW, §2.

At every contact \(q\) on a smaller chart, write \(\ell_q\) for the obstacle tangent. Uniformly,
\[
       c|x-q|^2\le u_j(x)-\ell_q(x)\le C|x-q|^2                        \tag{4}
\]
on a fixed small disk about \(q\). The lower inequality is obstacle convexity. For the upper, use the section argument of STW, Lemma 3.3. If \(t=u_j(x)-\ell_q(x)>0\) is small, the section \(E=\{u_j-\ell_q<t\}\) lies in \(B_{\sqrt{t/c}}(q)\). Its gradient image after subtracting the tangent contains the interior of \(t(E-q)^\circ\), by minimizing against any slope in that interior. The polar here is taken on the closure. This dilated polar contains a ball of radius \(\sqrt{ct}\) and a point of norm \(\ge t/|x-q|\) by support at \(x\). Its volume is thus at least \(c' t^{(n-1)/2} t/|x-q|\), whereas (3) gives at most \(C' t^{n/2}\). This proves the bound, with uniform small radii by the slope bound. In particular the graph is differentiable at contacts with gradient \(D G_j\).

Every free point on a still smaller chart has a smooth locally uniformly convex graph neighborhood. To apply STW, Lemma 2.3, observe that no straight segment from this point in the graph can reach a contact, by the contact tangent and strict obstacle convexity. Nor can one reach the outer chart boundary: fixed-length segments there are excluded for large \(j\) by uniform convergence to a strictly convex graph. More explicitly, the points joined affinely to the chosen point in a closed intermediate disk form a compact star-shaped set inside the free region. Thicken this set by a sufficiently small open ball. On that star-shaped neighborhood the cone interpolating from the point to the boundary is strictly above the graph on every open ray, since equality at an intermediate point would force affinity all the way to that boundary. Apply STW, Lemma 2.3 and its stated consequence immediately following the proof, and Proposition 2.1. To make the domain issue explicit, the thickening is star-shaped even with respect to the added open ball about the point. For every supporting slope at the point the supporting-plane gap on the thickened boundary is strictly positive, uniformly over that boundary and over all these slopes by compactness. The small sections used in the proof of STW, Lemma 2.3, are therefore the sections of the convex function on the **whole chart disk**, convex and compactly contained in the free thickening: any excursion outside would cross its boundary. Likewise the dual gap is zero precisely on the slopes at the center. Slopes with small dual gap remain close to that compact set, and their maximizing points remain inside the thickening by the same boundary separation (at zero gap all are joined affinely to the center). Thus the primal and dual small sections in the cone argument do not require convexity of a free component. This argument uses only local free maximality; no affine boundary datum is required along the contact set.

## 3. Uniform free-point estimates, including the shrinking scale

We claim uniform upper and positive lower Hessian bounds at all free points on compact smaller charts. Suppose a sequence violates such bounds. Pass to a subsequence on a common chart with the points converging. If their distances from contact in the chart are bounded below (including an empty contact set there), a whole fixed smaller ball is free and the graphs converge to a strictly convex smooth limit. Then the interior estimates of TW, §4, apply uniformly. This argument needs no contact chart in that case: center a rotated spherical chart at the radial direction of each bad point, which stays in its inner disk, and use the strict midpoint separation of the spherical limit on every fixed smaller ball. If the distances instead have a subsequence tending to zero, the closest contacts are eventually inside the chart with fixed clearance. The elementary modulus argument justifying this invocation is detailed below.

Otherwise let \(\rho_j\downarrow0\) be the projected distance from the bad point to the nearest contact \(q_j\). Scale by
\[
 U_j(y)=\rho_j^{-2}(u_j-\ell_{q_j})(q_j+\rho_j y),\qquad
 x_j=q_j+\rho_j e_j,\quad |e_j|=1,
\]
where \(x_j\) is the bad point. By (4), on disks of radii tending to infinity,
\[
                      c|y|^2\le U_j(y)\le C|y|^2.                   \tag{5}
\]
The graph Hessians have not changed under this scaling, (3) still holds, and free maximality is unchanged. Pass to \(e_j\to e\) and local uniform convergence \(U_j\to U\) on \(\mathbb R^n\). The free balls \(B_{1/2}(e_j)\) alone need not initially have a uniform strict convexity modulus.

Use the dual gaps
\[
 D_j(P)=\max_y\{P\cdot(y-e_j)-U_j(y)+U_j(e_j)\},                     \tag{6}
\]
taking the maximum on closed expanding disks within (5). For \(D_j(P)\le1\) the slopes \(P\) are uniformly bounded by testing \(y=e_j\pm v\) for unit \(v\), and all maximizing points lie in a fixed bounded set by (5), hence in the interior. More generally the \(D_j\) converge locally uniformly to the analogous finite convex function \(D\) on the entire dual space by the same compactness of maximizers for bounded \(P\).

Choose fixed \(0<\epsilon<1\) less than the uniform quadratic lower constant of the obstacles. If \(D_j(P)<\epsilon\), a maximizing \(y\) cannot be a contact: then \(P\) would be the obstacle gradient there and the value in (6) would be at least \(c|y-e_j|^2\ge c\) by the choice of the nearest contact. Thus it is a smooth, locally uniformly convex free point and is unique by convexity. On the bounded convex domain \(E_j=\{D_j<\epsilon\}\) the function \(D_j\) is smooth strictly convex,
\[
             \nabla D_j=y-e_j,\qquad D^2D_j=(D^2U_j(y))^{-1}.
\]
In particular \(\nabla D_j\) is uniformly bounded and \(\det D^2D_j\ge c'>0\) by (3).

The dual equation is the homogeneous Euler equation for the determinant power \(1-\alpha\). To see the exponent directly, perturb \(D_j\) by a smooth compactly supported test in \(E_j\) times a small parameter of either sign. Its gradient is still a diffeomorphism onto the same image: in old gradient coordinates this map is the identity plus a small smooth compactly supported perturbation, extended by the identity outside. Taking the inverse Legendre transform with the translations and constants of (6) fixed therefore changes \(U_j\) only on a compact set of free points, preserving convexity. Change of variables from \(y\) to \(P\) converts the primal integral into \(\int_{E_j}(\det D^2D_j)^{1-\alpha}\), also for the perturbed graph. Differentiation and the divergence-free cofactor identity give the equation in [STW, Lemma 2.2](https://maths-people.anu.edu.au/~wang/publications/3-MathZ2006.pdf#page=5) with \(\theta=1-\alpha\), i.e. the scalar being twice differentiated is \((\det D^2D_j)^{-\alpha}\). Apply that lemma to \(D_j-\epsilon\), vanishing on \(\partial E_j\): on \(\{D_j<\epsilon/2\}\) one has a fixed lower distance bound by the Lipschitz estimate, and depth at most \(\epsilon\). Thus the dual determinants are also uniformly bounded above there.

The limit \(D\) has minimum zero: take a subsequential limit of \(DU_j(e_j)\), which are bounded. On the bounded convex domain \(\{D<\epsilon/3\}\), its Monge–Ampère measure is bounded above and below by positive multiples of Lebesgue measure by weak continuity. Since the boundary value is constant, Caffarelli localization and interior regularity give strict convexity and \(C^1\) regularity there. In particular the minimum is unique, say at \(P_0\). Consequently \(\partial U(e)=\{P_0\}\) by (6), and all slopes of \(U\) at points in a small ball around \(e\) belong to \(\{D<\epsilon/3\}\) by local boundedness and closedness of the subgradient graph. Differentiability of \(D\) there implies each such slope can occur at only one point of \(U\). Thus \(U\) is strictly convex on a neighborhood of \(e\).

Now restrict to a fixed small free ball about \(e\) within this neighborhood. For a sequence of smooth strictly convex affine maximal graphs converging uniformly on a larger ball to a strictly convex limit, the modulus in [TW, (4.5)](https://arxiv.org/pdf/math/0405541#page=16) has a common positive lower bound function on a compactly contained ball. At each fixed distance \(r>0\), supporting-plane gaps for pairs separated by at least \(r\) have a positive infimum: otherwise a limiting pair and a limiting slope, bounded by convexity on the larger ball, contradict strict convexity of the limit or of one member of a finite head. This proves the assertion about the whole modulus without any specified decay rate as \(r\downarrow0\). TW, Lemmas 4.1–4.2 and Theorem 4.2, give two-sided determinant bounds and uniform interior \(C^{4,\beta}\) bounds for fixed \(0<\beta<1\). These bound every Hessian eigenvalue above and away from zero at \(e_j\), a contradiction. The same modulus argument applies to the fixed-scale case above. Higher estimates on compact free balls follow by bootstrapping the smooth uniformly elliptic equations.

The gradient is now uniformly Lipschitz on small charts. Along segments it is Lipschitz on each free interval by the uniform Hessian bound and on the contact set by equality with \(DG_j\); use the first and last contact along the segment and continuity of the gradient, the latter also following from differentiability of the convex graph everywhere. At a.e. contact its Hessian dominates \(D^2G_j\) by touching. Thus both Hessian bounds hold a.e. throughout. By the graph and radial second form formulas in §1 and the uniform angle and slope bounds coming from spherical convergence, \(p_j\) is \(C^{1,1}\) with
\[
               aI\le R_{p_j}\le bI,\qquad a\le p_j\le b              \tag{7}
\]
for fixed positive constants. In detail, the changes between the radial and graph parameters are uniformly bi-Lipschitz with bounded first derivatives and Lipschitz first derivatives, since the bodies stay transverse to the rays, and the graph second form is the Hessian divided by the graph area factor. This transfers the inequalities as estimates on the same second form. The sequence argument gives (7) uniformly for all maximizing bodies in some \(C^2\) neighborhood of the unit sphere.

## 4. Stationary uniqueness by compactness of the normalized difference

The estimates (7) allow small smooth positive test variations of \(p\), and both signs away from contact. Hence all the maximizers above are stationary. The derivative formula paired with \(\mu_p\) also holds on \(C^{1,1}\) tests by smooth approximation uniformly and in \(W^{2,1}\), since the coefficients in the derivative are bounded.

On the fixed bounds (7), for \(p,q\) satisfying them, \(z=q-p\), there are constants \(c,C>0\) such that
\[
 \mathcal A(q)-\mathcal A(p)
       \le D\mathcal A(p)[z]-c\|R_z\|_2^2+C\|z\|_2^2.                 \tag{8}
\]
Indeed in the matrix variable alone the second derivative of \((\det R)^\alpha\) in direction \(H\) is
\[
 \alpha(\det R)^\alpha
 \big[\alpha(\operatorname{tr}(R^{-1}H))^2-\operatorname{tr}((R^{-1}H)^2)\big].
\]
This is uniformly negative definite since \(n\alpha<1\), by applying the trace inequality to \(R^{-1/2}HR^{-1/2}\). In the full integrand the other second derivatives are bounded. Absorb the mixed term by Young's inequality and integrate the second variation on the line segment. Taking \(p=1\), \(q=p_j\) in (8), spherical convergence of the areas and the identity
\[
                 D\mathcal A(1)[\phi]=-n(1-\alpha)\int_{S^n}\phi
\]
give \(\|R_{p_j}-I\|_2\to0\). Thus the asserted smallness (2) holds in a sufficiently small neighborhood for any prescribed \(\delta>0\).

Suppose no \(\delta\) gives uniqueness of stationary points satisfying (2), (7). Take distinct pairs \(p_j,q_j\) stationary for common obstacles \(h_j\), both satisfying (7) and (2) with \(\delta\to0\). At contact for \(p_j\), \(q_j-p_j\ge0\), so \(D\mathcal A(p_j)[q_j-p_j]\le0\); likewise with the roles reversed. Adding both instances of (8) gives
\[
                   c\|R_{q_j-p_j}\|_2^2\le C\|q_j-p_j\|_2^2 .
\]
It follows that
\[
 k_j=(q_j-p_j)/\|q_j-p_j\|_2
\]
is bounded in \(W^{2,2}\), since the Hessian is \(R_{k_j}-k_j I\) and the gradient is controlled by integration by parts. Pass to a subsequence converging strongly in \(W^{1,2}\) to \(k\) with \(\|k\|_2=1\).

Let \(f\) be a bounded smooth nonnegative function with bounded first two derivatives, vanishing on \([0,\infty)\) and strictly positive on \((-\infty,0)\). By support of the first reaction,
\[
 0=\int f(k_j)\,d\mu_{p_j}
    =n(1-\alpha)\int_{S^n} f(k_j)+o(1).                              \tag{9}
\]
Indeed the coefficients of the derivative of (1) at \(p_j\) converge in measure to their values at 1 and are uniformly bounded by (7). Their differences multiply functions bounded by a fixed constant times
\[
                       1+|\nabla^2 k_j|+|\nabla k_j|^2.
\]
This family is uniformly integrable: the Hessians are bounded in \(L^2\), the gradients converge strongly in \(L^2\). Hence the integrated errors tend to zero by truncation. Each composition is a valid \(C^{1,1}\) test; no uniform bound on its own \(C^{1,1}\) norm is needed. Equation (9) implies \(k\ge0\) a.e. The other reaction tested against \(f(-k_j)\) implies \(k\le0\), contradicting the normalization. This proves stationary uniqueness in the class.

## 5. Stability

For nearby smooth obstacles tending in \(C^2\) to another in the chosen neighborhood, existence, compactness and uniqueness imply uniform convergence of maximizing reciprocal radii, and convergence of areas. Indeed the upper limit follows by upper semicontinuity, and each slightly contracted copy about the origin of the limiting maximizer fits eventually, giving the lower limit by scaling. The uniform bounds (7) give weak-* convergence of \(R_{p_j}\) to \(R_p\) in \(L^\infty\), since the distributional limit is known. Thus \(D\mathcal A(p)[p_j-p]\to0\). Equation (8) gives strong \(L^2\) convergence of \(R_{p_j}\), hence convergence of the derivative coefficients on smooth tests. This proves the asserted weak continuity of reactions.

We will also use the immediate smooth local convergence on compact subpatches strictly free in the limit. Indeed the gap is uniform there for nearby obstacles. In graph coordinates the preceding uniform Hessian bounds give the strict convexity modulus in TW, §4. Applying the estimates there and bootstrapping gives all fixed higher bounds on smaller free patches. The uniform limit then identifies every smooth subsequential limit. The smooth graph-to-radial parameter change transfers this convergence back to \(p_j\). \(\square\)
