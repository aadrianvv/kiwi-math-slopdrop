# Planar illumination at large levels: sharp homothety and circle defects

For a plane convex body \(K\), let \(Q_\delta=K^\delta=\{J_K\le\delta\}\), where \(J_K(x)=|\operatorname{conv}(K\cup\{x\})|-|K|\). Define the two absolute Hausdorff errors
\[
 e_{\mathrm{hom}}(\delta)=\inf_{z,\lambda>0}d_H(Q_\delta,z+\lambda K),
 \qquad e_{\mathrm{disk}}(\delta)=\inf_{z,R>0}d_H(Q_\delta,z+R B_2^2).
\]
Here \(z\) ranges over the plane in each infimum. The statements below concern the \(\delta>0\) illumination formulation of [Horváth–Lángi, Question 1](https://link.springer.com/content/pdf/10.1007/s10711-022-00673-y.pdf#page=8) and the [final Question 2 about circular levels](https://link.springer.com/content/pdf/10.1007/s10711-022-00673-y.pdf#page=11). They do not decide either question for arbitrary individual levels.

**Theorem.** (i) If \(K\) is not a translate of a centrally symmetric Radon ball, then \(e_{\mathrm{hom}}(\delta)/\delta\) tends to a strictly positive limit. For a nonelliptical Radon ball, put \(M_K(\eta)=\sup\{S_K(I):I\text{ is a normal arc of angular length }\le\eta\}\), where \(S_K\) is the surface-area measure. Then
\[
 e_{\mathrm{hom}}(\delta)\ \asymp_K\ M_K(1/\delta).
\]
The error is identically zero for ellipses. In particular every nonellipse has no homothetic illumination levels for all sufficiently large \(\delta\), and every rate \(\Theta_K(\delta^{-\alpha})\), \(0\le\alpha\le1\), occurs for some nonellipse. In the Radon nonellipse case, the error tends to zero precisely when there is no nontrivial boundary segment, and is \(\Theta_K(\delta^{-1})\) precisely when \(S_K\) has bounded density.

(ii) If \(K\) is not of constant width, then \(e_{\mathrm{disk}}(\delta)/\delta\) tends to a strictly positive limit. If it has constant width \(w>0\), let \(h=h_K\), \(S_K=f\,d\theta\), and
\[
 M(\theta)=\int_{\theta-\pi/2}^{\theta+\pi/2}h(\phi)f(\phi)\,d\phi .
\]
Then
\[
 \lim_{\delta\to\infty} e_{\mathrm{disk}}(\delta)
 =\inf_{a\in\mathbf R,\ z\in\mathbf R^2}
       \big\|M(\theta)/w-a-z\cdot u_\theta\big\|_\infty .
\]
This limit is zero exactly for disks, which have zero error at every level. In particular a non-disk has no circular illumination levels for all sufficiently large \(\delta\).

The usual Radon characterization by rotational polarity and the four-quadrant construction are classical; see [Martini–Swanepoel, §4](https://arxiv.org/pdf/math/0409200#page=6) and [Balestro–Martini–Teixeira](https://arxiv.org/abs/1602.06567). Our use of the far-field correction is distinct from [Jerónimo–Castro's planar all-level fixed-center rigidity](https://ems.press/content/serial-article-files/45535#page=3). In dimensions at least three, the homothety exclusion at large levels follows already from the leading limit and [Zhang's November 2026 preprint, Theorem 1.1 on Petty's polar projection problem](https://arxiv.org/pdf/2611.17926#page=2) (also [Chen's independent Theorem 1.1](https://hexagonmath.org/pdf/2611.00401v1)); their conclusion fails to exclude planar Radon curves. The new conclusions here identify the planar errors including collapse with singular curvature.

## 1. Leading limit and positive linear cases

We use \(J_K(x)=\tfrac12\int(x\cdot n-h(n))_+\,dS_K(n)\). It follows by adding visible-facet triangles for polygons, then passing by Hausdorff approximation and weak continuity of \(S_K\). Translate \(0\) inside \(K\). With \(b(u)\) the length of the projection onto \(u^\perp\), Cauchy's projection formula and \(\int n\,dS_K=0\) give \(J_K(tu)=t b(u)/2+O_K(1)\) uniformly. More precisely \(0\le t b(u)/2-J_K(tu)\le |K|\), so \(\delta^{-1}Q_\delta\to D\), with radial function \(r_D=2/b\). The family of positive homothets of a fixed \(K\) is closed among full-dimensional Hausdorff limits: volumes force the positive scales to converge to a positive number, and translations are bounded. The same holds for disks. Distance to either family is 1-Lipschitz in the first body, and both families are invariant under scaling. Thus each normalized error tends to the corresponding distance from \(D\). The body \(D\) is symmetric. It is a homothet of \(K\) exactly when \(K\), recentered, is symmetric with \(r_K(u)b(u)/2=C\) constant, equivalently \(r_K(u)h_K(Ru)=C\) for the rotation \(R\) by \(\pi/2\); this is the Radon polarity condition \(K^\circ=C^{-1} R K\). And \(D\) is a disk exactly when \(b\) is constant, i.e. \(K\) has constant width. This proves both positive linear cases.

## 2. Best homothety for a Radon ball

Assume \(K=-K\) and \(r(u)h(Ru)=C>0\), writing \(r=r_K\). Pair \(n\) and \(-n\) in the hinge identity:
\[
 J_K(t r(u)u)=tC-|K|/2+E_t(u),\qquad
 E_t(u)=\tfrac14\int(h(n)-t r(u)|u\cdot n|)_+\,dS_K(n).
 \tag{1}
\]
The kernel is supported on two arcs of angular length \(O_K(1/t)\) near \(\pm Ru\), and is bounded below by a positive constant on smaller arcs of length \(c_K/t\) there. Covering a longer arc by a fixed number of shorter ones shows \(M_K(a\eta)\asymp_a M_K(\eta)\) at each fixed \(a>0\); hence
\[
 \max_u E_t(u)\asymp_K M_K(1/t).
 \tag{2}
\]
The weak limit, including singular curvature measures, is
\[
 tE_t(u)\,d\theta(u)\ \longrightarrow\ \frac{1}{2C} R_*(h^3\,dS_K).
 \tag{3}
\]
To see this, integrate first in \(u\) against a continuous test. With the angular displacement \(s/t\) from \(u_0=\pm Rn\), the integrand tends to \((h(n)-r(u_0)|s|)_+\), on a uniformly bounded \(s\)-interval. The integral of this triangle is \(h(n)^2/r(u_0)=h(n)^3/C\). Fubini, dominated convergence and symmetry give (3). In particular \(\int E_t\,d\theta=O_K(t^{-1})\).

If \(S_K\) has no bounded density, then \(M_K(\eta)/\eta\to\infty\): for any \(A>0\), some interval of length \(l>0\) has mass \(>2Al\) (uniform interval bounds imply an absolutely continuous measure with bounded density). Cover it by at most \(l/\eta+1\) intervals of length \(\eta\), and let \(\eta\downarrow0\). Thus in this case the difference between the maximum and minimum of \(E_t\) is of order \(M_K(1/t)\) by (2) and the mean bound. If \(S_K\) has bounded density then \(M_K(\eta)\asymp_K\eta\). Unless \(K\) is an ellipse, the limit in (3) is not constant angle density: if it were, the planar support equation would be \(h+h''=a h^{-3}\) in distributions with \(a>0\), so \(h\) would be \(C^2\) and would equal the elliptical solution with the same positive initial data by ODE uniqueness. For completeness, choose \(M\succ0\) with \(M_{11}=h(0)^2\), \(M_{12}=h(0)h'(0)\), and \(\det M=a\); direct differentiation shows \(\sqrt{u^TMu}\) is that solution. A mean-zero continuous test distinguishing the nonconstant limit in (3) forces \(\operatorname{osc} E_t\ge c_K/t\) for all large \(t\). This proves in either case that \(\operatorname{osc} E_t\asymp_K M_K(1/t)\) for nonellipses.

Write \(r_{Q_\delta}(u)=s_\delta(u)r(u)\) and \(\tau=(\delta+|K|/2)/C\). Formula (1) gives \(s_\delta(u)=\tau-E_{s_\delta(u)}(u)/C\); in particular \(\tau-O_K(1)\le s_\delta\le\tau\). For any \(s,t\) in this range, the Lipschitz bound in the integrand only needs normals in arcs of length \(O_K(1/\tau)\), and for those normals \(|u\cdot n|\le C_K/\tau\). Hence \(\|E_s-E_t\|_\infty\le C_K |s-t| M_K(1/\tau)/\tau\), also when \(s=s_\delta(u)\) is chosen pointwise. It follows that \(\operatorname{osc}s_\delta\asymp_K M_K(1/\delta)\).

For centered symmetric bodies, translations cannot improve the Hausdorff error, by testing paired support directions \(u,-u\). Set \(a=\min r\), \(b_0=\max r\) and \(s_{\min}=\min s_\delta\). If the centered error at factor \(\lambda\) is \(\epsilon\), the inclusions \(Q_\delta\subset\lambda K+\epsilon B\subset(\lambda+\epsilon/a)K\) and \(\lambda K\subset Q_\delta+\epsilon B\subset(1+\epsilon/(a s_{\min}))Q_\delta\) give \(\max s_\delta-\lambda\le\epsilon/a\) and \(\lambda-\min s_\delta\le\epsilon/a\). Conversely choose \(\lambda\) at the midpoint of the extreme scales and compare corresponding rays, bounding the error by \(b_0\operatorname{osc}s_\delta/2\). This completes the claimed order. The characterization of vanishing follows because \(M_K(\eta)\) tends to the size of the largest atom (or zero) by compactness, and a planar area-measure atom is exactly a nontrivial supporting segment.

For the sharp range of rates, use the classical Radon ball with \(\ell_p\) arcs in quadrants I and III, and conjugate \(\ell_q\) arcs in II and IV, \(1/p+1/q=1\). Its support in each quadrant equals the dual norm from that quadrant (points in another quadrant cannot beat the corresponding unit-axis endpoints), so the polar is its quarter rotation. For \(p>2\), on an \(\ell_p\) side near an axis, say \(x^p+y^p=1\), the normal angle from that axis is \(\asymp y^{p-1}\), with arclength comparable to \(y\). More precisely the local density in angle is of order \(\theta^{1/(p-1)-1}\) by differentiation. The conjugate \(q<2\) side has bounded density, and so do all compact subarcs away from the axes. Thus \(M_K(\eta)\asymp\eta^{1/(p-1)}\) and every \(0<\alpha<1\) occurs. A regular hexagon is Radon and gives \(\alpha=0\). For \(\alpha=1\), take a small smooth nonzero perturbation of a circular first-quadrant arc supported away from the axes, preserving positive curvature, and use the classical rotated-polar construction in the next quadrant. For a perturbation small in \(C^2\) the reciprocal radial curve there is smooth with positive curvature; it agrees with the circular arc near each axis since the corresponding support directions see only the unchanged first-quadrant portions, with a uniform gap to the perturbation region. The joins are smooth, and the body is not an ellipse because its boundary has an open circular arc as well as a noncircular part. It has bounded curvature-radius density and gives the endpoint.

## 3. Best disk at constant width

Suppose \(K\) has width \(w=2a>0\). Write \(h=a+g\) with \(g(\theta+\pi)=-g(\theta)\). The planar identity \(S_K=h+h''\) in distributions gives \(S_K+(-\mathrm{id})_*S_K=w\,d\theta\). Thus it has a bounded nonnegative density \(f=a+g+g''\), with \(g\in C^{1,1}\). In the hinge formula at \(x=t u_\theta\), replace the positive part by \(\mathbf 1_{\{u_\theta\cdot n>0\}}(t u_\theta\cdot n-h(n))\). The correction is supported in two arcs of length \(O_K(t^{-1})\), is bounded there, and integrating against bounded \(f\) gives a uniform \(O_K(t^{-1})\). Therefore
\[
 J_K(tu_\theta)=w t/2-M(\theta)/2+O_K(t^{-1}).
\]
The radial function of \(Q_\delta\) is \(2\delta/w+M(\theta)/w+O_K(\delta^{-1})\) by solving this relation. Its support function is \(2\delta/w+M(\theta)/w+o_K(1)\) uniformly: when maximizing \(r_{Q_\delta}(v)(u\cdot v)\), any direction beating the choice \(v=u\) must satisfy \(1-u\cdot v=O_K(1/\delta)\); use uniform continuity of \(M\) and the upper bound \(u\cdot v\le1\). Since the supports of translated disks are \(R+z\cdot u_\theta\), distance in uniform norm gives the claimed limit (an optimizing constant difference from \(2\delta/w\) stays bounded, so the positive-radius restriction is inactive).

The subspace of constants and first harmonics is closed. Finally \(M\) is absolutely continuous, with derivative
\[
 M'(\theta)=(hf)(\theta+\pi/2)-(hf)(\theta-\pi/2)
           =w(2g+g'')(\theta+\pi/2)\quad\text{a.e.}
\]
The second equality is obtained by multiplying \((a+g)(a+g+g'')\) and subtracting its antipodal value. Thus if \(M\) is constant plus first harmonic, \(g''+2g\) is first harmonic. On the periodic circle the eigenvalues \(2-k^2\) never vanish at integral \(k\); hence \(g\) itself is first harmonic. This means \(h=a+z\cdot u_\theta\) and \(K\) is a translated disk. Conversely a disk yields concentric disk levels by rotational symmetry. This proves (ii).
