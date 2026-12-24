# Equichordal contact in every tangent section does not force concentric balls

**Theorem.** In every dimension \(d\ge3\), there are nested real-analytic strictly convex bodies \(L\subset\operatorname{int}K\), both with positive principal curvatures, neither a ball, such that every hyperplane supporting \(L\) at \(x\) cuts \(K\) in a body with equichordal point \(x\). The common length in that section depends on the supporting hyperplane. This works arbitrarily close to **any** strictly nested pair of concentric balls.

This refutes [Aguilar–Arteaga, Ayala–Figueroa, Jerónimo–Castro and Morales–Amaya, Conjecture 2](https://arxiv.org/pdf/2308.02956v1#page=3), retained in [their February 2026 version, pp. 3–4](https://arxiv.org/pdf/2308.02956v2#page=3). Equichordal in each section means all line chords of that one section through its contact point have the same length, not one length shared by all sections. The latter is the stronger hypothesis of [Jerónimo–Castro, Jimenez–Lopez and Morales–Amaya, Theorem 7](https://arxiv.org/pdf/2108.12753#page=17), which does force concentric balls. Our inner body varies and is not a ball. No assertion is made for a prescribed spherical inner body.

## 1. An endpoint envelope with an exact kernel

Let \(M\subset\mathbb R^d\) be a real-analytic strictly convex hypersurface, with outer normal \(n\), positive shape operator \(S=D n\), and its induced metric. Let \(c>0\) be a real-analytic function on \(M\), with tangent gradient \(p=\nabla_M c\) satisfying \(|p|<2\). For unit \(u\in T_xM\), prescribe the trial endpoint
\[
  Y(x,u)=x+r(x,u)u,\qquad
  r(x,u)=\frac{c(x)}2\left(1+\frac{\langle p(x),u\rangle}{2}\right).
  \tag{1}
\]
In each tangent plane the prescribed two opposite radii sum to \(c(x)\). The issue is whether all these endpoints lie on one convex hypersurface. The following two tensor identities are sufficient for the required differential rank:
\[
    S=a\left(I-\frac{p\otimes p}{4}\right),\qquad
    I+\frac c4\nabla_M^2c+\frac12p\otimes p=\mu S
    \tag{2}
\]
for scalar functions \(a>0,\mu\). Interpret bilinear forms as self-adjoint maps under the induced metric.

In fact let \(V\in T_xM\) satisfy \(\langle SV,u\rangle=0\), put \(W=V-\langle V,u\rangle u\) and \(\xi=\langle p,u\rangle\). Use the tangent vector to the unit tangent bundle for which the base velocity is \(V\) and the covariant velocity of \(u\) is \(-W/r\), which is perpendicular to \(u\). Its ambient velocity for \(u\) is also \(-W/r\), since the normal component is \(-\langle SV,u\rangle n=0\). The first identity in (2) gives
\[
 \langle V,u\rangle=\frac{\langle p,V\rangle\xi}{4},
 \qquad
 \langle p,W\rangle=\langle p,V\rangle(1-\xi^2/4).
\]
Differentiating (1) along this vector yields
\[
\begin{split}
 \dot r&=\left(\tfrac12+\tfrac{\xi}{4}\right)\langle p,V\rangle
             +\tfrac c4\nabla_M^2c(V,u)-\tfrac c{4r}\langle p,W\rangle\\
        &=\tfrac12\xi\langle p,V\rangle+\tfrac c4\nabla_M^2c(V,u),\\
 \dot Y&=\bigl(\langle V,u\rangle+\dot r\bigr)u=0.
\end{split}
\]
The last equality is the second identity in (2). The possible \(V\)'s form a space of dimension \(d-2\), and their lifted vectors are independent because they have those base components. The unit tangent bundle has dimension \(2d-3\), so \(D Y\) has rank at most \(d-1\).

## 2. Constructing a rotating meridian satisfying both identities

Choose arbitrary \(R_0>0,\ c_0>0\). Use the meridian tangent angle \(\theta\in[0,\pi]\) of a hypersurface of revolution in \(\mathbb R^{d-1}\times\mathbb R\), oriented from the bottom pole to the top pole. Its meridian will be \((R(\theta),Z(\theta))\). For a real parameter \(\beta\) near zero set \(R=U\sin\theta\), and determine \(c,U,Z\) by the analytic initial-value problem
\[
\begin{gathered}
 \Delta=1-\frac{\beta^2\sin^2\theta}{4c^6},\qquad
 c'=\frac{\beta U\sin\theta}{c^3\Delta},\qquad
 \frac{U'}U=\frac{\beta^2\sin\theta\cos\theta}{4c^6\Delta},\qquad
 Z'=\frac{U\sin\theta}{\Delta}, \\
 (c(0),U(0),Z(0))=(c_0,R_0,-R_0).
 \tag{3}
\end{gathered}
\]
Primes here are angle derivatives. At \(\beta=0\) the exact solution is \(c=c_0,\ U=R_0,\ Z=-R_0\cos\theta\). Analytic ODE existence and continuous dependence on a compact interval give a solution for all sufficiently small \(|\beta|\) on a neighborhood of \([0,\pi]\), with \(c,U,\Delta>0\) and smooth convergence to the stated solution. Around each endpoint \(0,\pi\) the right-hand sides for \(c,U,Z\) are odd in the local angle variable for fixed state. Uniqueness under reflecting that angle makes \(c,U,Z\) even about each endpoint, while \(R\) is odd with nonzero first derivative there. Consequently \(Z\) and \(c\) are analytic functions of \(R^2\) near each pole; rotation gives a real-analytic closed hypersurface and an analytic function on it with no polar singularities.

Indeed (3) gives \(R'=U\cos\theta/\Delta\), so arclength \(s\) along the meridian satisfies \(ds/d\theta=U/\Delta\); its unit tangent is \((\cos\theta,\sin\theta)\). The outward normal at azimuth \(e\in S^{d-2}\) is \(n=(\sin\theta\,e,-\cos\theta)\). The meridian radius as function of \(Z\) has slope \(\cot\theta\), strictly decreasing on the interior, since \(Z'>0\) there. Thus the solids \(|y|\le R(Z)\) form a convex body \(L_\beta\). The principal curvature is \(a=\sin\theta/R=1/U\) in the \(d-2\) rotational directions, and \(b=d\theta/ds=\Delta/U\) in the meridian direction; both extend positively to the poles. Write \(g=dc/ds=\beta c^{-3}\sin\theta\), so \(p=g e_s\), where \(e_s\) is the meridian unit tangent. Then \(b=a(1-g^2/4)\) proves the first identity in (2).

The Hessian of \(c\) in the rotational directions is \(g k\) times the metric, where \(k=R_s/R=\cos\theta/R\). Its meridian coefficient is \(g_s\), with mixed components zero: the induced metric has meridian arclength and a rotational sphere of radius \(R(s)\). Differentiate \(g c^3=\beta\sin\theta\) to get
\[
             g_s=\Delta\,g k-\frac{3g^2}{c}.
\]
It follows that
\[
  1+\frac c4g_s+\frac12g^2
       =\Delta\left(1+\frac c4g k\right).
\]
The left side is the meridian coefficient of the second tensor in (2); the bracket is its rotational coefficient. The curvature coefficients have the same ratio \(b/a=\Delta\), so the second identity in (2) holds throughout the nonpolar part, and extends to the poles by continuity. For \(\beta>0\), \(g>0\) and \(a>b\) on the interior of the meridian, so \(c\) varies and \(L_\beta\) is not a ball.

## 3. Gluing all the endpoints into the actual outer body

Parametrize \(\partial L_\beta\) by its unit outer normal \(n\), writing the point as \(X_\beta(n)\). The formula above is an analytic parametrization in this variable even at the poles: \(X_\beta=(U n_{\mathrm{hor}},Z)\) with the even analytic meridian coefficients. Its tangent plane direction is \(n^\perp\). Hence for all \(\beta\) the domain of (1) is the **same** compact smooth manifold \(\mathcal T=\{(n,u)\in S^{d-1}\times S^{d-1}:\langle n,u\rangle=0\}\). The endpoint map \(Y_\beta\) is analytic there and tends smoothly to \(Y_0(n,u)=R_0 n+(c_0/2)u\), whose norm is \(R_1=\sqrt{R_0^2+(c_0/2)^2}>R_0\).

Consider the radial projection \(P_\beta=Y_\beta/|Y_\beta|:\mathcal T\to S^{d-1}\). At \(\beta=0\), it is a submersion since rotations in the domain induce all tangent variations at the target. For a fixed target \(w\), its fibre consists of \(n\in S^{d-1}\) with \(\langle n,w\rangle=R_0/R_1\) and the uniquely determined \(u=(R_1 w-R_0 n)/(c_0/2)\). This is a connected \(S^{d-2}\). For small \(\beta\), the map stays a submersion, uniformly by compactness. Its fibres stay connected, as can be seen directly: use fixed Riemannian metrics and solve \(D P_\beta\cdot V_\beta=-\partial_\beta P_\beta\) by the smooth right inverse \(D P_\beta^*(D P_\beta D P_\beta^*)^{-1}\). The parameter-dependent vector field \(V_\beta\) has a flow on the compact domain sending each fibre of \(P_0\) diffeomorphically to the corresponding fibre of \(P_\beta\), by the chain rule and the inverse flow.

Section 1 gives \(\operatorname{rank} D Y_\beta\le d-1\). Since \(P_\beta\) is a submersion and factors through \(Y_\beta\), their differential kernels are identical. In particular \(|Y_\beta|\) is constant on each **connected** fibre of \(P_\beta\), giving one well-defined radial function \(H_\beta(w)>0\) on the target sphere. Local analytic sections of the submersion give analyticity of \(H_\beta\); the same local sections depending smoothly on \(\beta\) over a finite cover show \(H_\beta\to R_1\) in \(C^2\). This verifies that no extraneous sheet or self-intersecting radial profile was taken from the endpoint envelope.

Define \(K_\beta\) by this radial function. The gauge \(|y|/H_\beta(y/|y|)\) is close to \(|y|/R_1\) in \(C^2\) on the unit sphere; its Hessian is positive on the tangential complement to the radial direction and zero in the radial direction by homogeneity. Thus the gauge is convex off the origin along every line, and on lines through zero it is a two-slope convex function as well. This gives a convex body with positive principal curvatures. For small \(\beta\), \(L_\beta\subset\operatorname{int}K_\beta\) by the fixed gap \(R_1-R_0\) at \(\beta=0\).

Finally, at any \(x\in\partial L_\beta\), the intersection with the tangent ray \(x+\mathbb R_+u\) meets \(\partial K_\beta\) **exactly** at \(Y_\beta(x,u)\): the starting point is strictly inside, and a convex body has one terminal point on such a ray. Hence the full chord in its tangent hyperplane through \(x\) has length \(r(x,u)+r(x,-u)=c(x)\), independent of \(u\). All hyperplanes supporting \(L_\beta\) are these tangent hyperplanes, each with a unique contact. For nonpolar \(x\) and \(\beta>0\) the radial values vary with \(u\). A Euclidean ball section is a round ball in its plane and has only its center as an equichordal point (an off-center point has different chords in the direction to the center and perpendicular to it). Therefore \(K_\beta\) is not a ball either. Given any prescribed nested concentric radii \(R_0<R_1\), take \(c_0=2\sqrt{R_1^2-R_0^2}\) and then let \(\beta\downarrow0\).
