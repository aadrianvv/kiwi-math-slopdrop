# Nonuniqueness from all tangent cap volumes: Yaskin–Zhang Problem 1.4

17 December 2026. Exact counterexamples in every \(n\ge2\), with all three bodies origin symmetric, analytic, and of positive principal curvatures. The prescribed common inner body may depend on the example. In particular, this is not a counterexample with a prescribed Euclidean ball as inner body.

## 1. Statement and construction

If \(D\subset\operatorname{int}K\) is a convex body, put
$$
\mathcal C_{K,D}(u)=\operatorname{vol}_n\{x\in K:x\cdot u\ge h_D(u)\},\qquad u\in S^{n-1}.
$$
**Theorem.** In every dimension \(n\ge2\) there are distinct \(K_+,K_-\) and a common \(D\subset \operatorname{int}(K_+\cap K_-)\) with \(\mathcal C_{K_+,D}=\mathcal C_{K_-,D}\). All three bodies can be taken origin symmetric with real-analytic boundaries and positive principal curvatures. In our construction the two outer bodies have equal volume because they are reflected copies; they are not the same set.

Let \(f(u)=\operatorname{Re}(u_1+i u_2)^4\) on \(S^{n-1}\), and let \(K_+(\varepsilon),K_-(\varepsilon)\) be the radial bodies with radial functions \(1+\varepsilon f\) and \(1-\varepsilon f\) respectively, where \(\varepsilon\) is real and sufficiently small. These are strictly convex: the homogeneous extension of \(1/(1\pm\varepsilon f)\) has positive spherical support Hessian for small \(\varepsilon\) by \(C^2\)-closeness to the constant 1 support, so it defines a convex body; its polar has the desired radial function. Equivalently the homogeneous Hessian in tangent directions is \(\nabla_S^2h+hI\) while the radial direction is null, and across lines through zero the extension is convex by evenness and positivity. The body's radial parametrization is analytic and \(C^2\) close to that of the sphere, hence regular with positive principal curvatures. All radial functions are even. If \(R\) is reflection in any one of the four distinct hyperplanes forming \(f^{-1}(0)\) off the sphere, \(f(Ru)=-f(u)\) (in the two coordinates this is reflection in a zero line of \(\cos 4\theta\)), so \(RK_+=K_-\). The bodies differ for every \(\varepsilon\ne0\).

For \(u\in S^{n-1}\), \(t>0\), define the signed cap difference
$$
G(u,t,\varepsilon)=\operatorname{vol}_n(K_+(\varepsilon)\cap\{x\cdot u\ge t\})
-\operatorname{vol}_n(K_-(\varepsilon)\cap\{x\cdot u\ge t\}).
$$
We construct an even analytic function \(t_\varepsilon(u)\), uniformly close in \(C^2\) to the constant \(t_0=\sqrt{3/(n+4)}\), with \(G(u,t_\varepsilon(u),\varepsilon)=0\).

## 2. Joint cap analyticity and exact division

Here is an elementary fixed-domain justification of real analyticity in \((u,t,\varepsilon)\) for \(t\) near any fixed \(t_0\in(0,1)\). For one of the bodies write \(r(\omega)=1\pm\varepsilon f(\omega)\). Integrating on radial rays gives cap volume
$$
\frac1n\int_{\omega\cdot u>0}
\left(r(\omega)^n-\left(\frac{t}{\omega\cdot u}\right)^n\right)
{\bf 1}_{(\omega\cdot u)r(\omega)\ge t}\,d\sigma(\omega).                  \tag{1}
$$
Work in a local real-analytic orthonormal frame for \(u^\perp\) (e.g. Gram–Schmidt applied to appropriate fixed vectors locally). Write
\(\omega=s u+\sqrt{1-s^2}\,\eta\), with \(0<s<1\), \(\eta\in S^{n-2}\) in this frame. The surface element is \((1-s^2)^{(n-3)/2}\,ds\,d\sigma(\eta)\); the formula includes the two-point sphere when \(n=2\). Fix a compact \(s\)-interval in \((0,1)\) containing \(t_0\) in its interior. Uniformly for \(u,\eta,t\) and small \(\varepsilon\), the scalar equation \(s r(\omega)=t\) has one root \(s=s_*(u,\eta,t,\varepsilon)\) in that interval, with derivative in \(s\) close to 1 throughout that interval. Outside the interval the inequalities are strictly determined, with \(s r(\omega)<t\) below it and \(s r(\omega)>t\) above it, by the uniform bounds on \(r\) and restriction of \(t\) to a smaller neighborhood. Thus the indicator means \(s\ge s_*\).

Choose a fixed \(s_0<1\) above the interval. On \([s_0,1]\) the integrand is a finite polynomial in \(\varepsilon\) and \(t\), with coefficients depending analytically on the local frame and with integrably bounded \(s\)-dependence. This holds even at the latitude pole \(s=1\), since the only explicit singular weight for \(n\ge2\) is the integrable \((1-s^2)^{(n-3)/2}\) and no derivative in \(s\) is being taken there. On \([s_*,s_0]\) all \(s\)-expressions are analytic in a neighborhood of a compact subinterval of \((0,1)\). The analytic implicit function theorem gives analytic \(s_*\), with common local analytic bounds in the parameters on the compact \(\eta\)-domain. Changing \(s\) to \(s_*+v(s_0-s_*)\), \(0\le v\le1\), gives a fixed domain of integration. Equivalently take sufficiently small complex parameter neighborhoods, use the implicit function and the same nonzero \(s\)-derivative on a finite cover of the \(\eta\)-domain, and use uniform holomorphic bounds under the integral on both pieces. This proves the required joint analyticity, including at any \(u\) on the axis \(u_1=u_2=0\) by the local frame construction. The factor \(1/n\) in (1) comes from radial volume, and there is no boundary contribution in differentiating (1) at \(\varepsilon=0\) because the bracket vanishes at \(s=t\). Therefore
$$
\left.\partial_\varepsilon G(u,t,\varepsilon)\right|_{\varepsilon=0}
=2\int_{\omega\cdot u\ge t}f(\omega)\,d\sigma(\omega).                      \tag{2}
$$

The analytic quotient
$$
\mathcal G(u,t,\varepsilon)=\frac{G(u,t,\varepsilon)}{2\varepsilon f(u)}   \tag{3}
$$
extends across both sets of zeros. First divide by \(2\varepsilon\), since \(G(u,t,0)=0\). The resulting analytic function is odd under any reflection in a zero hyperplane of \(f\), since that reflection swaps the bodies. It thus vanishes on each reflecting hyperplane. Away from \(u_1=u_2=0\), a zero point is on exactly one such hyperplane and division by the corresponding transverse real-analytic coordinate follows by its power series or the integral of its derivative. At \(u_1=u_2=0\) (only \(n\ge3\)), use \(u_1,u_2\) as two local coordinates on the sphere, completing them with coordinates in the axis. The four distinct linear factors of \(f\) are transverse linear functions of these coordinates one at a time. After dividing by any already used factors, the quotient still vanishes on each remaining hyperplane: off the zero intersections this is immediate, and then follows everywhere by continuity and density. Divide successively by the four factors. The local extensions agree on overlaps by continuity, since where \(\varepsilon f\ne0\) the quotient is fixed. This proves (3) is real analytic globally in \(u\) near the common parameters; no loss of regularity at simultaneous zeros is needed.

## 3. The simple scalar resonance and the inner support

Write the homogeneous harmonic quartic as \(f(x)=T(x,x,x,x)\), with \(T\) symmetric and trace free in any pair of slots; trace-free follows from \(\Delta f=0\). For \(\eta\) uniform on the sphere in \(u^\perp\), its second and fourth moments are respectively \(P_{ij}/(n-1)\) and
\((P_{ij}P_{kl}+P_{ik}P_{jl}+P_{il}P_{jk})/((n-1)(n+1))\), where \(P=I-u u^T\). These follow by rotational invariance and contraction of the unit norm. In particular they also hold in orthogonal dimension 1. By symmetry the odd moments vanish. By the trace-free property,
$$
\mathbb E_\eta f(su+\sqrt{1-s^2}\,\eta)
=f(u)\left[s^4-\frac{6s^2(1-s^2)}{n-1}
+\frac{3(1-s^2)^2}{(n-1)(n+1)}\right].
$$
Integrating against the latitude weight, (2)–(3) show that, including at the zeros of \(f\),
$$
\mathcal G(u,t,0)=\frac{|S^{n-2}|}{(n-1)(n+1)}
t(1-t^2)^{(n-1)/2} \bigl((n+4)t^2-3\bigr).                              \tag{4}
$$
Indeed the right side vanishes at \(t=1\); differentiating it gives the negative of the latitude integrand after cancellation of \(f(u)\). It has the simple root \(t_0=\sqrt{3/(n+4)}\in(0,1)\).

The real-analytic implicit function theorem gives a unique solution \(t_\varepsilon(u)\) near \(t_0\), jointly analytic in local \(u,\varepsilon\). Compactness and the nonzero uniform \(t\)-derivative in (4) give a uniform neighborhood and hence a globally defined analytic function for all small \(\varepsilon\), tending to \(t_0\) in \(C^2\). Since \(K_\pm\) are origin symmetric, \(G(-u,t,\varepsilon)=G(u,t,\varepsilon)\), and \(f\) is even. Uniqueness makes \(t_\varepsilon\) even. For small \(\varepsilon\), \(t_\varepsilon>0\) and \(\nabla_S^2t_\varepsilon+t_\varepsilon I\) is positive definite. Consequently \(t_\varepsilon\) is the support of an origin-symmetric, real-analytic positively curved convex body \(D_\varepsilon\). For completeness the gradient of its convex homogeneous support extension furnishes the inverse Gauss parametrization; the positive support Hessian gives a regular analytic surface and positive principal radii. Also \(\max t_\varepsilon<1-|\varepsilon|\|f\|_\infty\) for sufficiently small \(\varepsilon\), so \(D_\varepsilon\) lies strictly in both outer bodies, which contain the ball of that radius. Equation (3) now yields equal caps in all directions, including on the four reflection hyperplanes directly by continuity. This proves the theorem.

The same calculation isolates the reason the prescribed-inner formulation matters: we allow the matching offset to be an analytic function of the normal, and use the \(C^2\) open condition for it to be an actual convex support function. No claim that the offset is constant or that we can specify it in advance is needed. Once the pair has been chosen, \(D_\varepsilon\) is a fixed, prescribed inner body for both data sets. The conclusion refuted in the question is literal equality of the two outer sets, not uniqueness modulo orthogonal transformations.

## 4. Exact source scope and priority

- [Yaskin and Zhang, *Non-central sections of convex bodies*, arXiv:1509.08174 (2015), Problem 1.4, p. 2](https://arxiv.org/pdf/1509.08174#page=2) asks exactly whether the volumes of the outward caps on every supporting hyperplane of a given inner convex body determine the outer body. Their Theorem 3.7 requires data for **two admissible** inner bodies in the plane, which is not the single-body problem. Corollary 3.8 proves planar uniqueness when the inner is a disk and the cap data are constant; neither restriction is used here.
- [Makai and Martini, *Unique local determination of convex bodies*, Theorem 4](https://arxiv.org/abs/1602.00959) treats small outer deformations of the **inner body** and their limiting data. Here the outer pair approaches the unit ball, but the inner approaches the strictly smaller ball of radius \(t_0\).
- [Ryabogin and Yaskin, *On counterexamples in questions of unique determination of convex bodies*](https://arxiv.org/abs/1201.0544) includes symmetric slabs and structural examples for other sectional/projection data. [Yaskin and Yaskina, *Thick sections of convex bodies*](https://doi.org/10.1016/j.aam.2015.09.010) specifies a fixed-width slab datum, not one outward cap on each supporting plane of a prescribed common full-dimensional body. The relation is worth noting: for our centered symmetric equal-volume pair, the outward cap equality automatically gives equality of the centered **variable-width** slab volumes at widths \(2t_\varepsilon(u)\). This is not claimed as a result for fixed-width slabs.
- The [2026 Hexagon counterexample](https://hexagonmath.org/2611.00442v1) is for Barker–Larman **section areas** with spherical inner body in dimension 3, distinct from the cap-volume datum here. Targeted searches in those scopes and for single-tangent-body cap counterexamples by reflection, dihedral symmetry, or near-spherical harmonic deformations did not locate the same result. Priority is provisional.


## 5. In the plane one outer can be a disk, and the other is noncongruent

**Planar strengthening.** The two outer bodies can be the unit disk \(B\) and a different origin-symmetric real-analytic positively curved body \(K_\varepsilon\) of the same area, with the inner likewise analytic and positively curved. The resulting inner body is not a disk or an ellipse.

Put \(f(\theta)=\cos(4\theta)\), \(r_\varepsilon(\theta)^2=1+\varepsilon f(\theta)\), and use \(r_\varepsilon\) as the radial function of \(K_\varepsilon\). Convexity, analyticity, and strict positive curvature for small \(\varepsilon\) follow as in §1; the radial area formula gives \(|K_\varepsilon|=\pi\). Set \(t_*=1/\sqrt2\) and
$$
U(\theta,t,\varepsilon)=|K_\varepsilon\cap\{x\cdot u_\theta\ge t\}|-|B\cap\{x\cdot u_\theta\ge t\}|.
$$
This is jointly analytic by the proof of §2 (that proof also works with an analytic radial perturbation rather than one linear in \(\varepsilon\); the analytic integrations remain bounded on fixed parameter neighborhoods). At \(t=t_*\), the aperture for the disk consists of the angular interval \(I=[\theta-\pi/4,\theta+\pi/4]\). Formula (1), using the squared radial function, shows
$$
U(\theta,t_*,\varepsilon)\ge
\frac{\varepsilon}{2}\int_I f(\phi)\,d\phi=0.                             \tag{5}
$$
Indeed in the positive-part radial integral one may instead use the signed integrand restricted to \(I\), which can only decrease its value. If \(f(\theta)=0\), then \(f(\theta\pm\pi/4)=-f(\theta)=0\), so the endpoints of the angular aperture have not moved at all: they still satisfy the threshold equation and are the only two endpoints by the transverse-root argument in §2. Thus equality holds in (5), and the two bodies meet the line \(u_\theta\cdot x=t_*\) in the same chord, with the original endpoints on the unit circle. The derivative of the cap with respect to \(t\) is minus the chord length (parallel volume slicing and continuity), so also \(U_t(\theta,t_*,\varepsilon)=0\) at these angles, for all small real \(\varepsilon\).

Since \(U(\theta,t,0)=0\), the quotient \(V=U/\varepsilon\) is analytic. Each zero of \(f\) is simple. At those angles, \(U(\theta,t_*,\varepsilon)\) and its first angular derivative vanish, the latter by (5) and the differentiable minimum property. Hence \(V(\theta,t_*,\varepsilon)\) is divisible locally by \(f(\theta)^2\). Similarly \(V_t(\theta,t_*,\varepsilon)\) is divisible by \(f(\theta)\). These statements hold at \(\varepsilon=0\) by analyticity, or by continuity for the vanishing functions and derivatives. Taylor expansion with analytic remainder around \(t_*\) therefore gives an analytic function
$$
W(\theta,z,\varepsilon)=\frac{V(\theta,t_*+f(\theta)z,\varepsilon)}{f(\theta)^2},
$$
now including the zeros of \(f\). At \(\varepsilon=0\), radial differentiation as in (2) gives
$$
V(\theta,t,0)=\frac12\int_{\theta-\arccos t}^{\theta+\arccos t}f(\phi)\,d\phi
=f(\theta)L(t),\qquad L(t)=\frac{\sin(4\arccos t)}4.
$$
Thus \(W(\theta,0,0)=0\) and \(W_z(\theta,0,0)=L'(t_*)\ne0\), uniformly in \(\theta\), including at the nodes by the extension. The analytic implicit function theorem on the compact circle furnishes a small global analytic solution \(z_\varepsilon(\theta)\). Then \(h_\varepsilon(\theta)=t_*+f(\theta)z_\varepsilon(\theta)\) is the desired common inner support: it is close to \(t_*\) in \(C^2\), has positive support Hessian, and gives \(U(\theta,h_\varepsilon(\theta),\varepsilon)=0\). It is invariant under quarter turns by uniqueness and symmetry of all data in the construction. Consequently its body is centered and lies strictly inside both outer bodies for small \(\varepsilon\).

At any nonnode and \(\varepsilon\ne0\), the signed bracket in the proof of (5) is nonzero at an old aperture endpoint, with value \(-\varepsilon f(\theta)\). Consequently on a positive-length interval near that endpoint, either the outside positive part or the removal of the inside negative part contributes strictly to (5). So \(U(\theta,t_*,\varepsilon)>0\) at nonnodes and \(h_\varepsilon\) is not constant (it is exactly \(t_*\) at nodes). A quarter-turn-invariant centered ellipse is a disk; hence this inner is neither. The outer \(K_\varepsilon\) is not a disk: it is centered and has nonconstant radial function. This variant therefore also refutes uniqueness up to congruence in the plane, still for the **general prescribed inner body** problem of Yaskin–Zhang.
