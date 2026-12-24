# Exact Faber-norm limit for piecewise Dini Jordan curves without cusps

Let \(\Gamma\) be a piecewise Dini-smooth Jordan curve as in Miña-Díaz–Rubin–Wennman: finitely many regular \(C^1\) arcs whose tangent moduli are Dini, including at the endpoints. Assume the exterior angles \(\pi\kappa_j\) at all joins satisfy \(0<\kappa_j<2\); flat joins \(\kappa_j=1\) are permitted. Let \(\Phi\) be the canonical exterior conformal map, \(\gamma(t)=\Phi^{-1}(e^{it})\), and \(F_n\) the polynomial part of \(\Phi^n\) (leading coefficient \(\operatorname{cap}(\Gamma)^{-n}\)). Define
\[
 q_\kappa(u)=-\frac{\kappa\sin(\pi\kappa)}{\pi}
            \frac{u^{\kappa-1}}{u^{2\kappa}-2u^\kappa\cos(\pi\kappa)+1},
 \qquad
 G_\kappa(x)=e^{ix}+\int_0^\infty e^{-ixu}q_\kappa(u)\,du.
 \tag{1}
\]
For \(\kappa=1\) put \(q_1=0\). Then
\[
 \boxed{\displaystyle
  \lim_{n\to\infty}\|F_n\|_\Gamma
     =\max\{1,\ \max_j M(\kappa_j)\},\qquad
  M(\kappa)=\sup_{x\ge0}|G_\kappa(x)| .}
 \tag{2}
\]
The entire geometry dependence is through the angles. For \(1\le\kappa<2\), \(M(\kappa)=\kappa\); for \(0<\kappa<1\), one has the strict inequalities \(1<M(\kappa)<2-\kappa\). In particular the circular lune \(C_{1/2}\) has an actual norm limit strictly between \(1\) and \(3/2\), with exact one-variable expression (1).

**Question and priority.** [Miña-Díaz–Rubin–Wennman, Theorem 2 and discussion after (1.8), pp.3–4](https://arxiv.org/pdf/2509.22588#page=3) prove the upper bound \(\max_j\max(\kappa_j,2-\kappa_j)\), the fixed-corner limits, and explicitly leave the exact limsup unknown when their upper bound is not attained by an exterior angle. Their displayed \(C_{1/2}\) motivates the above strict bounds. The known cases where an exterior angle already attains their upper bound (including convex curves, and curves with a corner of exterior angle \(2\pi\)) are not claimed as new. [Pritsker 1999, Theorem 1.1](https://doi.org/10.1090/S0002-9939-99-04891-1) has pointwise corner asymptotics; [Pritsker 2002, Theorem 1.1](https://doi.org/10.1006/jath.2002.3713) gives individual derivative asymptotics at analytic corners, which already determine the analytic-corner compact blowup profile via Taylor coefficients and normal families. [Miña-Díaz 2008, Theorem 2.3](https://arxiv.org/pdf/0706.1806#page=7) gives finer strong asymptotics on fixed sets away from analytically singular corners; [He 1995](https://doi.org/10.1016/0898-1221(95)00109-3) gives explicit polynomials for circular lunes. Here the new step is the exact *norm* over moving boundary points, with total-variation control of the scaled opposite-arc angular density, valid under the piecewise Dini assumption. We do not settle the remaining case of a zero exterior angle with no \(2\pi\) exterior angle elsewhere, and make no Chebyshev-norm claim in this note.

## 1. Angular representation and leading corner coordinates

Let \(z=\gamma(t_z)\) and \(k_z(t)=\Im(\gamma'(t)/(\gamma(t)-z))\) away from \(t_z\). The [Pommerenke representation in Miña-Díaz–Rubin–Wennman, Theorem 3 and (2.8), p.8](https://arxiv.org/pdf/2509.22588#page=8) says
\[
 F_n(z)=\kappa_z e^{int_z}+\frac1\pi \int_{\mathbb T}e^{int} k_z(t)\,dt, \tag{3}
\]
where \(\kappa_z\pi\) is the exterior angle (thus \(\kappa_z=1\) at regular points). The atomic term is included separately. Gaier's bounded-secant-variation result quoted there applies to the present piecewise Dini hypothesis, and the remaining derivative is an \(L^1\) density.

For a join \(v=\gamma(t_0)\), write \(\kappa=\kappa_v\). By [Pommerenke, *Conformal Maps at the Boundary*, Theorem 3.7](https://www.sciencedirect.com/science/article/abs/pii/S187457090280004X), the direct map at a Dini-smooth corner and its derivative have leading powers \(\kappa\) and \(\kappa-1\) with nonzero coefficients, uniformly up to the boundary. This theorem concerns a map *into* the corner domain, here the **exterior** domain, after a disk chart and a harmless chart at infinity. Equivalently, one can straighten the corner by \((z-v)^{1/\kappa}\) and apply the Dini Kellogg–Warschawski theorem: with an arc \(f(r)\) parametrized regularly from the corner, the derivative of \((f(t^\kappa)-v)^{1/\kappa}\) is
\[
 \left(\frac{f(t^\kappa)-v}{t^\kappa}\right)^{1/\kappa-1}f'(t^\kappa).
\]
Its modulus of continuity is bounded by the original Dini modulus composed with a fixed positive power, up to constants, since the quotient is an average of \(f'\). The two transformed derivatives match across the straightened join when oriented consistently. In the exterior half-plane coordinate \((w-e^{it_0})/e^{it_0}\), the two boundary phases are \(+iu\) and \(-iu\) to first order. Thus, for \(u\downarrow0\) and a common \(A\ne0\),
\[
 \begin{split}
 \gamma(t_0+u)-v&=A u^\kappa(1+o(1)),&
 \gamma'(t_0+u)&=\kappa A u^{\kappa-1}(1+o(1)),\\
 \gamma(t_0-u)-v&=A e^{-i\pi\kappa}u^\kappa(1+o(1)),&
 \gamma'(t_0-u)&=-\kappa A e^{-i\pi\kappa}u^{\kappa-1}(1+o(1)).
 \end{split} \tag{4}
\]
The derivative normalization also follows by integrating the leading derivative along a radial line to the prevertex. In particular \(|\gamma'|\) is integrable near every join. Distinct outgoing tangent rays, including the opposite rays when \(\kappa=1\), give in a small vertex chart
\[
 |\gamma(t_0-u)-\gamma(t_0+s)|\ge c(u^\kappa+s^\kappa),
   \qquad 0<u,s<d, \tag{5}
\]
for fixed \(c,d>0\).

## 2. A moving-boundary Fourier limit uniform in the rescaled frequency

Consider a regular \(z_s=\gamma(t_0+s)\) with \(s\downarrow0\), on the outgoing plus arc. On the complement of the fixed opposite half-chart \(t_0-d<t<t_0\),
\[
                  k_{z_s}\ \longrightarrow\ k_v\quad\text{in }L^1. \tag{6}
\]
To see this, away from \(v\) indexed by that complement, use distance from the diagonal and \(\gamma'\in L^1\). On the same local arc write \(f(r)\) in arclength, \(v=f(0)\), \(z_s=f(r_s)\). With \(\omega\) the tangent modulus, local regularity gives \(|f(r)-f(r_s)|\gtrsim|r-r_s|\), and subtraction of the real term \(1/(r-r_s)\) gives
\[
 \left|\Im\frac{f'(r)}{f(r)-f(r_s)}\right|
       \le C\frac{\omega(|r-r_s|)}{|r-r_s|}.
\]
For \(r_s<a\), its integral over \(0<r<2a\) is bounded by \(2C\int_0^{3a}\omega(y)\,dy/y\to0\). On the rest use dominated convergence. Reparameterizing back to \(t\) preserves the \(L^1\) estimate for these angular densities. This proves (6).

On the opposite half-chart and \(u>0\), define the rescaled signed density
\[
 B_s(u)=
  s\big[k_{z_s}(t_0-su)-{\bf1}_{\{u\ge1\}}k_v(t_0-su)\big]\,
                  {\bf1}_{\{u<d/s\}} .
\]
For \(u<1\), (4)–(5) give \(|B_s(u)|\le C u^{\kappa-1}\). For \(u\ge1\) use the identity
\[
 \frac{\gamma'}{\gamma-z_s}-\frac{\gamma'}{\gamma-v}
      =\frac{\gamma'(z_s-v)}{(\gamma-z_s)(\gamma-v)}
\]
to get \(|B_s(u)|\le C u^{-\kappa-1}\). Both bounds are integrable. For fixed \(u>0\), complex division in (4) shows \(B_s(u)\to \pi q_\kappa(u)\); the subtracted term has zero limit since \(s\gamma'(t_0-su)/(\gamma(t_0-su)-v)\to-\kappa/u\), real. In particular the sign \(-\sin(\pi\kappa)\) in (1) comes from the opposite-arc derivative being taken with respect to the increasing parameter \(t\). Hence \(B_s/\pi\to q_\kappa\) in \(L^1(0,\infty)\).

The missing \(k_v\) contribution on \(0<t_0-t<s\) has norm \(o(1)\), because \(k_v\in L^1\). Consequently (3) and (6) give, for *every* sequence \(s=s_n>0\), \(s_n\to0\),
\[
                        e^{-int_0} F_n(\gamma(t_0+s_n))
                           =G_\kappa(ns_n)+o(1). \tag{7}
\]
Indeed the fixed Fourier integral of \(k_v\) tends to zero and the error in replacing \(B_s/\pi\) by \(q_\kappa\) is bounded by their \(L^1\) distance, uniformly even when \(ns_n\to\infty\). On the other side the corresponding formula uses \(\overline{G_\kappa(ns_n)}\), by interchanging the signs of both phase coordinates and conjugating the local geometric expansion. At the join itself, (3) gives \(e^{-int_0}F_n(v)\to\kappa\). On compact subarcs avoiding joins, the known uniform limit of \(\Phi^{-n}F_n\) is \(1\) (also directly from (3) and the uniform Dini local-diagonal bound used for (6)).

## 3. Supremum and the strict reentrant-corner overshoot

Changing variable \(y=u^\kappa\) and integrating the Cauchy density gives
\[
      \int_0^\infty q_\kappa(u)\,du=\kappa-1,\qquad
      \int_0^\infty |q_\kappa(u)|\,du=|\kappa-1| .
\]
Thus \(G_\kappa(0)=\kappa\), and \(|G_\kappa(x)|\to1\) as \(x\to\infty\) by Riemann–Lebesgue. For a lower bound in (2), test points with \(s_n=x/n\) in (7) for any fixed \(x>0\), the actual join for \(x=0\), and a regular fixed point for \(1\). For the upper bound take maximizing boundary points and pass to a subsequence converging either to a regular point or to one join. In the latter case pass to one incident side or the exact join and apply (7). This proves (2) as an actual limit.

For \(\kappa\ge1\), the triangle inequality and \(x=0\) give \(M(\kappa)=\kappa\). For \(0<\kappa<1\), the strict triangle inequality for the Fourier transform of the positive density \(-q_\kappa\) gives \(|G_\kappa(x)|<2-\kappa\) at every \(x>0\). The strict bound holds also at \(x=0\), and continuity with limit \(1\) in modulus at infinity makes the supremum strictly below \(2-\kappa\).

To show \(M(\kappa)>1\), the \(u=0\) expansion in (1) yields
\[
 \int_0^\infty e^{-ixu}q_\kappa(u)\,du
       =-c_\kappa e^{-i\pi\kappa/2} x^{-\kappa}+o(x^{-\kappa}),
 \qquad c_\kappa=\frac{\kappa\sin(\pi\kappa)}{\pi}\Gamma(\kappa)>0 .
\]
For an elementary verification subtract the model \(-\kappa\sin(\pi\kappa)u^{\kappa-1}e^{-u}/\pi\), whose transform is the elementary Gamma integral. The remaining function and derivative are \(O(u^{2\kappa-1})\) and \(O(u^{2\kappa-2})\) near zero and integrable away from zero. Split at \(u=x^{-1}\) and integrate by parts once on the upper piece: the error is \(O(x^{-2\kappa})\), \(O(x^{-1}\log x)\), or \(O(x^{-1})\), according as \(2\kappa\) is less than, equal to, or greater than \(1\). Along \(x+\pi\kappa/2=(2j+1)\pi\) it follows that \(\Re(e^{-ix}G_\kappa(x))>1\) for large \(j\). This proves the claimed strict overshoot.

For the illustrated lune \(\kappa=1/2\), one may equivalently use
\[
 M(1/2)=\frac12\sup_{t\ge0}\left|1+\operatorname{erf}(e^{i\pi/4}t)\right|.
\]
Indeed \(u=v^2\) in (1) turns the correction into \(-\pi^{-1}\int_0^\infty e^{-ixv^2}/(1+v^2)\,dv=-\tfrac12 e^{ix}\operatorname{erfc}(\sqrt{ix})\). The last identity follows first for \(\Re z>0\) with \(z\) in place of \(ix\), by integrating \(1/(1+v^2)=\int_0^\infty e^{-a(1+v^2)}da\) for positive real \(z\) and analytically continuing; then take the boundary limit by dominated convergence. Numerical illustration is not needed for (2) or either strict inequality.
