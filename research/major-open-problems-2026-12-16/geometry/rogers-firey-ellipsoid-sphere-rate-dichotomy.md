# Rogers's worn stones: exactly when ellipsoids approximate faster

## 1. Target and theorem

[Croft–Falconer–Guy, *Unsolved Problems in Geometry*, A34, p. 43](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html) records: “Rogers conjectures that the stones should approach an ellipsoidal shape more rapidly than they approach a spherical shape.” It points to C. A. Rogers, Problem 4, p. 29 of [Larman–Rogers, Durham Symposium, Bull. London Math. Soc. 8 (1976), 1–33](https://doi.org/10.1112/blms/8.1.1). The proceedings publisher gives only a first-page preview, so the quoted wording is the problem book's, not a quotation of the original p. 29. This note treats best Hausdorff approximation to balls and ellipsoids, each with freely chosen center and scale. It also gives the rate dichotomy when their volume is constrained to equal the stone's. It does not assume a genericity quantifier or an uninspected metric in Rogers's original wording.

Let \(K_t\subset\mathbb R^d\), \(d\ge2\), evolve by inward Gauss curvature from a smooth uniformly convex body. Write \(\tau=\log(r(0)/r(t))\) for its volume time, where \(r(t)^d=|K_t|/|B^d|\), and let \(h(\tau,\cdot)\) be the support function of the body scaled by \(1/r(t)\) and translated to Steiner center zero. Let \(b(\tau)\) and \(e(\tau)\) be its best Hausdorff errors to a ball and an ellipsoid respectively. There is a unique traceless real symmetric matrix \(M\) such that
\[
 e^{d\tau}P_2(h(\tau)-1)\longrightarrow Y(x)=x^\top Mx.
\]
Here \(P_l\) is the orthogonal projector onto spherical harmonics of degree \(l\). If \(M\ne0\), set \(D=\lambda_{\max}(M)-\lambda_{\min}(M)>0\). Then, with \(a=e^{-d\tau}\),
\[
 b(\tau)\sim \frac D2\,a,\qquad
 e(\tau)\sim \frac{d(d+2)}{16(d+8)}\,D^2a^2,\qquad
 \frac{e(\tau)}{b(\tau)^2}\longrightarrow \frac{d(d+2)}{4(d+8)}. \tag{1}
\]
In ordinary time \(a=(T-t)/T\). For **every** initial body with \(M=0\), there is a dimension-dependent \(c_d>0\) such that \(c_d b(\tau)\le e(\tau)\le b(\tau)\) for all sufficiently large \(\tau\), including identically round bodies. Thus faster ellipsoidal approximation holds precisely in the nonzero-quadrupole case, for nonround trajectories. This case is open dense among smooth uniformly convex starting bodies (§6). Smooth nonround signed-permutation invariant examples instead satisfy \(e(\tau)=b(\tau)>0\) at every finite time (§7), so faster ellipsoidal approximation is not universal.

Prior scope. [Firey, *Shapes of worn stones*, Mathematika 21 (1974), 1–11](https://doi.org/10.1112/S0025579300005714) introduced the model and treated the centrally symmetric spherical limit under regularity assumptions. [Andrews, Invent. Math. 138 (1999), 151–161](https://researchportalplus.anu.edu.au/en/publications/gauss-curvature-flow-the-fate-of-the-rolling-stones/) proved the nonsymmetric round-point limit in \(\mathbb R^3\). We use the established \(C^\infty\) round-point convergence, for \(d\ge3\) as in [Brendle–Choi–Daskalopoulos, Acta Math. 219 (2017), Theorem 1 and §5](https://archive.intlpress.com/site/pub/files/_fulltext/journals/acta/2017/0219/0001/ACTA-2017-0219-0001-a001.pdf), and for \(d=2\) the classical convex curve-shortening theorem of [Gage–Hamilton](https://doi.org/10.4310/jdg/1214439902). In the Acta theorem the ellipsoidal limit for speed \(K^{1/(d+1)}\) is a *different flow*. Physical mechanisms allowing nonround limiting pebbles, e.g. [Hill, arXiv:2008.04155](https://arxiv.org/abs/2008.04155), are also different. Targeted checks for the Rogers wording, spherical-harmonic sharp rates and ellipsoidal approximation under classical Gauss curvature did not locate (1) or this dichotomy; no novelty is claimed for round-point convergence.

## 2. Unit-volume support equation and basic estimates

Use the sphere \(S^{d-1}\) with its round metric and surface measure. Write \(A(h)=\nabla^2 h+hI\) on tangent spaces. The unnormalized support evolution in the Gauss map parametrization is \(\partial_t h_{\rm old}=-(\det A(h_{\rm old}))^{-1}\). The Gauss map gives \(\frac{d}{dt}|K_t|=-|S^{d-1}|\), so \(r(t)^d=d(T-t)\), and \(\tau'(t)=r(t)^{-d}\). Translating a support function adds a first harmonic and does not change \(A\). Thus, after applying \(\Pi=I-P_0-P_1\), the centered normalized function satisfies the projected form of \(\partial_\tau h=h-(\det A(h))^{-1}\). The known smooth convergence to a rescaled round sphere gives \(h\to1\) in all \(C^k\): the chosen centering removes precisely the first harmonics, and the volume fixes the radius.

Put \(v=\Pi h\), so \(h=1+c(v)+v\). The volume formula
\[
 V(h)=\frac1d\int h\det A(h),\qquad DV(h)[w]=\int w\det A(h)
\]
follows from the area formula under the Gauss map and the normal-speed first variation of volume. On \(V(h)=|B^d|\), the scalar \(c(v)\) is locally analytic near \(v=0\) by the implicit function theorem in any Sobolev space \(H^s\) with integer \(s>(d-1)/2+2\). It has \(c(0)=0\), \(Dc(0)=0\). Moreover, for any convex normalized supports in this chart,
\[
 |c(v)|\le\|v\|_\infty,\qquad
 Dc(v)[w]=-\frac{\int w(\det A(h)-1)}{\int\det A(h)}
 \quad (P_0 w=0). \tag{2}
\]
The first inequality holds because strict support domination of the unit ball in either direction would give a strict volume inequality. The second holds by differentiating volume and subtracting the constant term from the integrand. In a small \(C^2\) neighborhood of zero, \(|Dc(v)[w]|\le C\|v\|_{C^2}\|w\|_2\), using \(|c(v)|\le\|v\|_\infty\).

Write \(B(v)=\nabla^2v+(v+c(v))I\), \(L=\Delta+d\), and
\[
 v' = L v + \Pi R(v),\qquad
 R(v)=1-\det(I+B(v))^{-1}-\operatorname{tr}B(v).
 \tag{3}
\]
Degree \(l\ge2\) has decay eigenvalue \(\Lambda_l=l(l+d-2)-d\); in particular \(\Lambda_2=d,\ \Lambda_3=2d+3,\ \Lambda_4=3d+8\). For \(\|v\|_{H^s}\) small, the standard Sobolev product/composition estimate for the smooth quadratic map of \(B\) in (3) is
\[
 \|R(v)\|_{H^{s-1}}\le C_s\|v\|_{H^s}\|v\|_{H^{s+1}}. \tag{4}
\]
Indeed \(B(v)\) is bounded in \(L^\infty\) by \(C_s\|v\|_{H^s}\), it is bounded in \(H^{s-1}\) by \(C_s\|v\|_{H^{s+1}}\), and the smooth matrix map vanishes to order two at zero. These composition estimates apply in a finite sphere atlas, or equivalently to the tangent tensor. The \(H^s\) norm is taken spectrally, so \(-\langle v,Lv\rangle_{H^s}\gtrsim_d\|v\|_{H^{s+1}}^2\), and is also at least \(d\|v\|_{H^s}^2\). The dual pairing of (4) against \(v\) is bounded by \(\|v\|_{H^{s+1}}\|R(v)\|_{H^{s-1}}\). Hence whenever this norm stays sufficiently small, for every fixed \(\eta>0\)
\[
 \|v(\tau_2)\|_{H^s}
 \le e^{-(d-\eta)(\tau_2-\tau_1)}\|v(\tau_1)\|_{H^s}.
 \tag{5}
\]
It holds after a late restart for arbitrary initial data, by known smooth convergence, and from time zero for sufficiently small \(H^s\) data by the first-exit argument. The same proof on an invariant subspace works with its first allowed eigenvalue in place of \(d\).

We also need an \(L^2\) estimate in which no derivative of the *difference* of data is lost. If \(v,w\) are uniformly \(C^4\)-small, let \(z=v-w\), \(\delta_*=\|v\|_{C^4}+\|w\|_{C^4}\). The smooth matrix difference in (3) has the form
\[
 R(v)-R(w)=A_*^{ij}\nabla_{ij}z+b_*(z+c(v)-c(w)),\qquad
 \|A_*\|_{C^2}+\|b_*\|_{C^2}\le C\delta_*.
 \tag{6}
\]
This is the pointwise mean-value identity between \(B(v)\) and \(B(w)\), with \(b_*=\operatorname{tr}A_*\). Formula (2) along the segment controls \(|c(v)-c(w)|\le C\delta_*\|z\|_2\). Multiplying (6) by \(z\) and integrating by parts gives a bound \(C\delta_*\|z\|_{H^1}^2\); pairing against a fixed degree-two harmonic and integrating twice gives
\[
 \|P_2(R(v)-R(w))\|_2\le C\delta_*\|z\|_2. \tag{7}
\]
Since, on \(\Pi L^2\), the \(L^2\) form of \(-L\) both controls \(H^1\) and is at least \(d\|z\|_2^2\), the difference of any two sufficiently small solutions on the interval satisfies
\[
 \|z(\tau_2)\|_2\le e^{-(d-\eta)(\tau_2-\tau_1)}\|z(\tau_1)\|_2. \tag{8}
\]

## 3. Exact second-order shape expansion

Apply (5) at any desired higher index and take a fixed \(0<\eta<d/4\). Then \(R(v)=O_{H^s}(e^{-2(d-\eta)\tau})\) for every fixed \(s\) by (4) one index higher. On degree two,
\[
 Y=\lim_{\tau\to\infty}e^{d\tau}P_2v(\tau),\qquad
 P_2v(\tau)=e^{-d\tau}Y-
       \int_\tau^\infty e^{d(s-\tau)}P_2R(v(s))\,ds. \tag{9}
\]
On degrees \(\ge3\), Duhamel with heat-decay rate \(\Lambda_3>2d\) gives \(O_{H^s}(e^{-2(d-\eta)\tau})\). These observations first improve \(v=O_{H^s}(e^{-d\tau})\), then by repeating with the improved remainder give \(v=e^{-d\tau}Y+O_{H^s}(e^{-2d\tau})\). The volume scalar is \(O(e^{-2d\tau})\). Set
\[
 Q(Y)=-\tfrac12\big((\operatorname{tr} B_Y)^2+\operatorname{tr}(B_Y^2)\big),
 \qquad B_Y=\nabla^2Y+YI.
\]
Then \(e^{2d\tau}R(v)\to Q(Y)\) in every fixed Sobolev norm by Taylor expansion. The tail integral (9) divided by \(e^{-2d\tau}\) yields second coefficient \(-P_2Q(Y)/d\). On degrees \(\ge3\), multiply forward Duhamel by \(e^{2d\tau}\); the initial term decays and the time convolution converges to \(((-L)-2d)^{-1}P_{\ge3}Q(Y)\), by the strict gap and bounded convergence. The constant coefficient is obtained by the second-order Taylor expansion of \(c(v)\). Consequently, for each fixed \(k\),
\[
 h=1+aY+a^2 Z+o_{C^k}(a^2). \tag{10}
\]

Here \(Z\) only has degrees \(0,2,4\). To compute its degree-four component, put \(P=I-xx^\top\) and compress \(M\) to the tangent space. Then \(B_Y=2M|_{T_x}-YI\),
\[
 \operatorname{tr}B_Y=-(d+1)Y,\quad
 \operatorname{tr}(B_Y^2)=4\operatorname{tr}M^2-8x^\top M^2x+(d+7)Y^2.
\]
The second equality uses \(\operatorname{tr}((PMP)^2)=\operatorname{tr}(M^2)-2x^\top M^2x+Y^2\) and \(\operatorname{tr}(PMP)=-Y\). Thus only \(Y^2\) contributes in degree four, and
\[
 P_4Z=-\frac{d^2+3d+8}{2(d+8)}\,P_4(Y^2),\qquad
 P_4(Z+\tfrac12Y^2)=-\frac{d(d+2)}{2(d+8)}\,P_4(Y^2). \tag{11}
\]

## 4. Best approximation and the exact constants

Hausdorff distance of compact convex bodies is the supremum norm of their support-function difference. Ball supports are \(r+c\cdot x\). For a leading even perturbation \(Y\), averaging \(x,-x\) shows the translation cannot improve the leading best error, and the optimal constant is the midrange of \(Y\). This gives the first equivalent in (1).

Ellipsoid supports are \(c\cdot x+\sqrt{x^\top Qx}\) with \(Q>0\). A trial \(Q=I+2aM+2a^2H\) gives
\[
 \sqrt{x^\top Qx}=1+aY+a^2(x^\top Hx-\tfrac12Y^2)+O(a^3)
\]
for any fixed symmetric \(H\). Conversely, an ellipsoid within \(O(a^2)\) of (10) has \(\|\sqrt{x^\top Qx}-1-aY\|_\infty=O(a^2)\) by taking even parts, and therefore \(\|Q-I-2aM\|=O(a^2)\). Its expansion of the same form has \(H\) uniformly bounded. The odd part of (10) is \(o(a^2)\), and removing an approximant's odd term cannot hurt approximation of an even function. Taking near minimizers and using these uniform expansions shows
\[
 \lim_{\tau\to\infty}a^{-2}e(\tau)
 =\operatorname{dist}_\infty(Z+\tfrac12Y^2,\mathcal H_0+\mathcal H_2)
 =\frac{d(d+2)}{2(d+8)}\operatorname{dist}_\infty(Y^2,\mathcal H_0+\mathcal H_2).
\]
The last equality uses (11) and the fact both functions have no degrees above four.

The remaining approximation constant is exactly \(D^2/8\). An upper bound follows by best affine approximation of \(u^2\) on the interval of values of \(Y\), using the chord shifted down by \(D^2/8\). For the reverse bound, restrict any quadratic to the unit circle in the span of maximal and minimal eigenvectors, and average independent sign flips of these two coordinates. This cannot worsen the error for \(Y^2\) and leaves a function affine in \(Y\) on that circle. The endpoint and midpoint second difference forces uniform error at least \(D^2/8\). This proves (1).

## 5. The zero-quadrupole case

Suppose \(Y=0\). Compare the solution with \(w=0\) in (7)–(8). By (5) and its improvement in §3, \(\|v(s)\|_{C^4}=O(e^{-ds})\) as \(s\to\infty\). For all large \(\tau\), applying (9) and then (7)–(8),
\[
 \|P_2v(\tau)\|_\infty
 \le C\int_\tau^\infty e^{d(s-\tau)}
        e^{-ds}e^{-(d-\eta)(s-\tau)}\|v(\tau)\|_2\,ds
 \le C' e^{-d\tau}\|v(\tau)\|_2. \tag{12}
\]
The finite-dimensional conversion from \(L^2\) to \(C^0\) is only on degree two. Therefore \(\|P_{\ge3}h\|_\infty\ge(1-o(1))\|v\|_\infty\). On the other hand, \(\|\Pi\|_{C^0\to C^0}<\infty\) and approximation by the ball of radius \(1+c(v)\) give
\(\|v\|_\infty/\|\Pi\|\le b\le\|v\|_\infty\). Take a near-best ellipsoid within \(2\|v\|_\infty\) of \(h\), if \(v\ne0\). By averaging even parts and (2), \(\|Q-I\|=O(\|v\|_\infty)\). Expansion of its support gives \(\|P_{\ge3}h_E\|_\infty=O(\|v\|_\infty^2)\), since the constant, linear and quadratic terms of the expansion are removed. Because \(P_{\ge3}=I-P_0-P_1-P_2\) is bounded on \(C^0\), this proves \(e\gtrsim_d\|v\|_\infty\ge b\) up to a positive constant for large \(\tau\). If \(v=0\) then both errors vanish.

If approximants must have unit-ball volume, the exponents and comparison are unchanged. In the nonzero case normalize the trial \(Q=I+2aM\) by multiplying its ellipsoid by \((\det Q)^{-1/(2d)}=1+O(a^2)\), which preserves the \(O(a^2)\) upper bound. The unconstrained errors remain lower bounds. In the zero case the fixed unit ball itself has error at most \(2\|v\|_\infty\) by (2), and the unconstrained ellipsoid lower bound still applies. Unnormalized errors for both families are the normalized errors times \(r(t)\), so the faster-versus-same distinction also holds without rescaling.

## 6. Genericity

At a small smooth starting profile with \(\|v_0\|_{H^s}\le\delta\), take \(s>(d-1)/2+4\). Energy (5) and embedding give \(\|v(\tau)\|_{C^4}\le C\delta e^{-(d-\eta)\tau}\) from time zero. The formula for the scattering coefficient is \(Y(v_0)=P_2v_0+\int_0^\infty e^{ds}P_2R(v(s))\,ds\). For any two such starting profiles, (7)–(8) therefore yield
\[
 \|(Y(v_0)-Y(w_0))-P_2(v_0-w_0)\|_2
 \le C\delta\|v_0-w_0\|_2, \tag{13}
\]
since \(2(d-\eta)>d\). Thus nonzero \(Y\) is open dense near the sphere (perturb in any degree-two direction).

Here is the passage to every starting shape, using only finite-time linearized density. Normalize and center the initial support; small additive smooth changes of \(v_0=P_{\ge2}h_0\) are permitted by the volume chart around this support, since \(\int\det A(h_0)>0\) and strict convexity is open. Choose a finite volume time \(u\) so the reference solution is inside the small chart of (13). Finite-time dependence for a smooth uniformly parabolic equation in a smooth open chart gives continuity of the time-\(u\) map in high Sobolev norms and differentiability along smooth one-parameter perturbations, with derivative the linearized evolution. In this case the equation is \(\Pi[h-\det A(h)^{-1}]\); the projection and the volume chart add bounded smooth scalar terms to its local second-order linearization. These finite-time dependence facts can equivalently be obtained by applying linear parabolic estimates to the difference quotient using mean-value coefficients, which converge on the compact time interval, then subtracting its limiting linear equation. The coefficients are uniformly elliptic and the reference support is smooth up to \(u\).

The linearized evolution has dense range in \(H=\Pi L^2\), even if the allowed input is restricted to smooth functions. For completeness, along this compact finite trajectory its principal coefficient is a smooth positive definite tensor. The derivative of the volume scalar is the bounded rank-one term \(-\int w\det A/\int\det A\). After integration by parts the linearized operator, and likewise its formal \(H\)-adjoint with time reversed, have the form \(-\mathscr A(s)+\mathscr B(s)\). Here \(\mathscr A\) is the positive self-adjoint compression to \(H\) of the principal divergence-form operator plus \(I\), \(\langle\mathscr A z,z\rangle\asymp\|z\|_{H^1}^2\), and \(\|\mathscr B z\|_2\le C\|z\|_{H^1}\). To see the adjoint assertion, the local second-order term is projected on both sides and has the same symmetric principal divergence term after taking adjoints; the remaining local terms are first order with smooth coefficients, and the scalar terms and their adjoints are bounded in \(L^2\). Smooth dependence on finite time gives \(|\langle\mathscr A'z,z\rangle|\le C\langle\mathscr A z,z\rangle\). If \(z\) is a nonzero solution of the reversed-time adjoint, it is smooth after its initial time. Wherever \(F=\|z\|_2^2>0\), \(N=\langle\mathscr A z,z\rangle/F\) satisfies
\[
 N'=\frac{\langle\mathscr A'z,z\rangle+2\langle\mathscr A z-Nz,-\mathscr A z+\mathscr Bz\rangle}{F}\le CN,
 \qquad
 (\log F)'\ge -2N-C\sqrt N.
\]
The inequality absorbs the cross term in \(-2\|\mathscr A z-Nz\|_2^2\). These two inequalities rule out a first vanishing time from any positive time with \(F>0\). Strong \(L^2\) continuity at the initial adjoint time and parabolic smoothing give the same conclusion for arbitrary nonzero \(L^2\) data. Thus no nonzero datum annihilates the linearized image of every smooth input, proving density.

If the initial reference trajectory has zero \(Y\), choose a smooth perturbation direction whose propagated linearized value is \(L^2\)-close to any prescribed nonzero degree-two vector. At time \(u\) the perturbed profile differs by \(\varepsilon\) times that value plus \(o_{L^2}(\varepsilon)\) and stays in the small chart. Take \(C\delta<1/4\) in (13) and the propagated value within \(1/4\) of the target's norm. Formula (13) then forces its restarted scattering coefficient to be nonzero for all sufficiently small \(\varepsilon\ne0\). Restarting at \(u\) multiplies the original coefficient by \(e^{-du}\), so nonzero is unchanged. Global openness also follows from the finite-time continuity and (13). This proves open density in the smooth, positively curved support topology (and likewise restricted to the centrally symmetric class by taking the even subspace throughout).

## 7. Exact equality for nonspherical symmetric examples

For an origin-centered body whose support \(h\) is invariant under all signed permutations, the best ellipsoid and ball errors agree without any approximation. First average the translated ellipsoid support at \(x,-x\), using evenness of \(h\); it is enough to consider centered ellipsoids. If \(\|h-\sqrt{x^\top Qx}\|_\infty\le\delta\), then pointwise
\[
 (\max(h-\delta,0))^2\le x^\top Qx\le(h+\delta)^2.
\]
The upper bound is legitimate since \(h\ge0\). Average \(Q\) under conjugation by signed permutations, obtaining \((\operatorname{tr}Q/d)I\) and the same inequalities. Its round support approximates just as well. The reverse inequality is immediate.

For a smooth uniformly convex example, start at \(h=1+c(\varepsilon Y_4)+\varepsilon Y_4\) with small nonzero \(\varepsilon\) and \(Y_4(x)=\sum x_i^4-3/(d+2)\) on the sphere. This is the nonzero harmonic restriction of \(\sum x_i^4-3|x|^4/(d+2)\), and \(A(h)>0\) by smallness. The flow preserves the symmetry by uniqueness, so degree two and odd modes are absent. Energy (5) in this subspace has first decay rate \(\Lambda_4=3d+8\). At a fixed sufficiently high index it gives \(O(|\varepsilon|e^{-(\Lambda_4-\eta)\tau})\) from time zero. Integrating the degree-four equation as in (9) then gives an asymptotic coefficient \(\varepsilon Y_4+O(\varepsilon^2)\ne0\), because the integrated quadratic remainder is \(O(\varepsilon^2)\). The flow cannot have become a sphere at a finite time: by forward uniqueness it would remain spherical, contradicting this coefficient. Thus \(e=b>0\) along the whole trajectory, already in the original three-dimensional centrally symmetric scope.