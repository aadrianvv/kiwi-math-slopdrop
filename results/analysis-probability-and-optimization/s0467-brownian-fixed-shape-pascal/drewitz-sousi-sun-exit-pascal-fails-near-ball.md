# Uniform-start Brownian exit survival also violates Pascal near the ball

Companion to [the fixed-shape Wiener sausage counterexample](peres-sousi-wiener-sausage-pascal-fails-near-ball.md). This addresses the *second*, distinct question in [Drewitz–Sousi–Sun, §5, author preprint p. 17](https://arxiv.org/pdf/1110.5592#page=17), about Brownian exit with the uniform initial distribution. The question is not a classification conjecturing all shapes, and we do not claim a shape-by-shape classification. Their positive symmetric-convex case via Anderson remains unchanged.

For every \(d\ge2\) there are bounded strictly convex real-analytic domains arbitrarily close to the ball in \(C^\infty\), a smooth deterministic path \(f\) with \(f(0)=0\), and a finite time \(T\), such that for \(X\) Brownian motion started uniformly in \(D\),
\[
\mathbb P\big(X_t+f(t)\in D\text{ for all }0\le t\le T\big)
>
\mathbb P\big(X_t\in D\text{ for all }0\le t\le T\big).
\]
The same conclusion holds when \(D\) in the survival event is replaced by its closure, the convention in the cited question.

## 1. The jump and smoothing tests

Write \(u_s(x)=P_x(H_{D^c}>s)\) on \(D\) and extend it by zero. The killed transition kernel is symmetric. For a jump from zero to \(w\) at split time \(\tau\), conditional survival to \(\tau+s\) therefore equals
\[
 J_{\tau,s}(w)=|D|^{-1}\int_D u_\tau(x)u_s(x+w)\,dx .
\]
Indeed integrating the killed kernel in its starting point, against the uniform starting law, produces density \(u_\tau(x)/|D|\) for the first endpoint before translation; the second factor is the independent future survival from the shifted point. The endpoint being on the boundary at the fixed split time is null. For fixed \(s>0\), \(u_s\) is globally Lipschitz after extension and \(\int_D\nabla u_s=0\) by its zero boundary values. Thus
\[
\lim_{\tau\downarrow0}\frac{\nabla J_{\tau,s}(0)}{\sqrt\tau}
 =
 -\frac{\sqrt{2/\pi}}{|D|}\int_{\partial D} n(z)\,\partial_n u_s(z)\,dS(z). \tag{1}
\]
To see this, differentiate under the integral and replace \(u_\tau\) by \(u_\tau-1\). In the inner collar \(x=z-\sqrt\tau\,w n(z)\), the probability \(1-u_\tau(x)\) converges uniformly at fixed \(w>0\) to \(2\bar\Phi(w)\) by Brownian scaling and the tangent-half-space comparison, precisely as in the outer collar of the first manuscript. The Gaussian maximum tail dominates away from the boundary, and \(\nabla u_s\) approaches \(n\partial_n u_s\) continuously from inside. Tubular integration gives (1).

If \(\phi>0\) is the ground-state eigenfunction of the Dirichlet Laplacian on \(D\), then \(u_s=e^{s\Delta_D/2}1\), and \(e^{\lambda_1s/2}u_s\to c\phi\) with \(c>0\), in \(C^1(\overline D)\). The \(L^2\) convergence is the spectral-gap expansion on a bounded connected domain; applying one fixed additional unit of the heat semigroup upgrades it to \(C^1\), by spectral bounds for powers of the Dirichlet Laplacian, elliptic regularity, and Sobolev embedding. Hence a nonzero vector \(\int n\partial_n\phi\) makes the right side of (1) nonzero for sufficiently large finite \(s\). Then for small enough \(\tau\) a sufficiently small jump strictly improves survival.

This strict improvement persists under smooth monotone interpolation during a window shrinking to the split time. On every path that survives the jump with interior pre- and post-jump endpoints, the segment joining those endpoints is a compact subset of \(D\) by convexity. Brownian continuity gives uniform positive clearance during the interpolating window once it is sufficiently short for that path. The path was already inside elsewhere. Thus the liminf survival probability of the smooth approximations is at least the jump survival probability, by Fatou. For the closed-domain version, first hitting a smooth convex boundary before the terminal time is followed immediately by leaving the closed body: project along the supporting outward normal and apply Brownian instantaneous outward oscillation after the stopping time, which is not changed by a smooth deterministic drift's \(O(h)\) increments. Hitting the boundary exactly at a fixed terminal or jump time is null by the endpoint density. This proves equality of the open and closed survival conventions used here.

## 2. Nearly spherical principal eigenfunctions with nonzero flux

Let \(n_0=d-1\) and \(v=d-2\). Let \(\lambda\) be the principal eigenvalue of \(-\Delta\) on the unit ball, and \(\phi_0(r)\) its positive radial eigenfunction normalized by \(\phi_0'(1)=-1\). Choose adjacent degrees \(\ell,\ell+1\), with \(\ell\ge2\) sufficiently large. Let \(f_\ell,f_{\ell+1}\) be the monic zonal spherical harmonics in \(u_1\) of those degrees. They can be defined as the monic orthogonal polynomials for the law of \(u_1\) under spherical area measure. In particular
\[
 A=\int u_1 f_\ell f_{\ell+1}\,d\sigma=\int f_{\ell+1}^2\,d\sigma>0
\]
since \(u_1 f_\ell-f_{\ell+1}\) has degree at most \(\ell\). Put \(f=f_\ell+f_{\ell+1}\). For \(j=\ell,\ell+1\), choose the regular radial solution
\[
 \phi_j''+\frac{n_0}{r}\phi_j'
     +\left(\lambda-\frac{j(j+v)}{r^2}\right)\phi_j=0,\qquad
 \phi_j(1)=1,
\]
and write \(\mu_j=\phi_j'(1)\). These regular solutions exist for sufficiently large \(j\), with \(\mu_j=j+O(j^{-1})\): the unnormalized regular solution is
\(r^j\sum_{k\ge0}(-\lambda r^2/4)^k/[k!\,(j+d/2)_k]\), and both the nonconstant contribution of the inner series and its derivative at \(1\) are \(O(j^{-1})\).

The exact Helmholtz field
\[
 P_\epsilon(r,u)=\phi_0(r)+\epsilon[
                \phi_\ell(r)f_\ell(u)+\phi_{\ell+1}(r)f_{\ell+1}(u)]
\]
has a unique zero near \(r=1\) given by an analytic radial graph \(r=R(u)\), by \(\phi_0'(1)=-1\) and the implicit function theorem. Let \(D_\epsilon\) be its interior. It is strictly convex for small \(\epsilon\), by \(C^2\) closeness to the ball, and \(P_\epsilon>0\) there: away from a boundary collar use positivity of \(\phi_0\), and in the collar use the uniformly negative radial derivative. Therefore \(P_\epsilon\) is its principal eigenfunction at eigenvalue \(\lambda\) (different Dirichlet eigenspaces are orthogonal; the ground state is positive). Both eigenfunction and radial graph are analytic.

Set \(K f_j=\mu_j f_j,\ \mathsf L f_j=j(j+v)f_j\), extending linearly on these two modes, and let \(\nabla\) denote spherical gradient. Taylor expanding the zero gives
\[
 R=1+\epsilon f+\epsilon^2 b+O(\epsilon^3),\qquad
 b=\frac{n_0}{2}f^2+fK f ,
\]
using \(\phi_0''(1)=n_0\). As in the exterior proof, the surface vector is \(n\,dS=(R^{n_0}u-R^{n_0-1}\nabla R)d\sigma\), and \(-\partial_n P_\epsilon=-P_r\sqrt{1+|\nabla R|^2/R^2}\). The product expansion is
\[
\int_{\partial D_\epsilon} n(-\partial_n P_\epsilon)\,dS
=\int_{\mathbb S^{d-1}}
 \left[u+\epsilon(-uKf-\nabla f)
 +\epsilon^2\left\{u\left(\tfrac{\lambda}{2}f^2-f\mathsf L f+
                               \tfrac12|\nabla f|^2\right)
                    +(f+Kf)\nabla f-\nabla b\right\}\right]d\sigma
 +O(\epsilon^3). \tag{2}
\]
For the radial expansion, \(A_0(r)=-r^{n_0}\phi_0'(r)\) has \(A_0(1)=1,A_0'(1)=0,A_0''(1)=-\lambda\), since \(A_0'(r)=\lambda r^{n_0}\phi_0(r)\). The order-two perturbative radial derivative gives \(-f(\mathsf L-\lambda)f\) using the stated radial equations. The remaining factors follow from \(R^{-1}=1-\epsilon f+O(\epsilon^2)\) and the normal formula.

The linear axial component is zero by harmonic orthogonality. For the quadratic axial component, only cross terms survive by parity. Put \(k_j=j(j+v)\). For the three groups in braces in (2), their coefficients divided by \(A\) are
\[
 \lambda-\tfrac12(k_\ell+k_{\ell+1}+n_0),\qquad
 n_0+(\ell+n_0)\mu_\ell-\ell\mu_{\ell+1},\qquad
 -n_0(n_0+\mu_\ell+\mu_{\ell+1}),
\]
respectively. This uses the spherical integration-by-parts identities
\(\int u_1\nabla f_\ell\cdot\nabla f_{\ell+1}=\tfrac12(k_\ell+k_{\ell+1}-n_0)A\),
\(\int f_\ell\nabla u_1\cdot\nabla f_{\ell+1}=(\ell+n_0)A\),
\(\int f_{\ell+1}\nabla u_1\cdot\nabla f_\ell=-\ell A\), and
\(\int e_1\cdot\nabla b=n_0\int u_1 b\).
The sum is
\[
 \lambda-\ell(\ell+n_0)-n_0^2+\ell\mu_\ell-(\ell+n_0)\mu_{\ell+1}.
\]
It is \(-\ell^2+O_d(\ell)\) and nonzero for sufficiently large fixed \(\ell\). Thus the flux component in (2) is nonzero for every sufficiently small \(\epsilon>0\). Applying §1 proves the assertion.