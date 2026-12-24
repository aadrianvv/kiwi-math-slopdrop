# A dimension-only small-density threshold for homothetic floating bodies

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r449.md). This is not peer review or formal verification.

Proposed proof, pending independent review.

## 1. Statement

For a convex body \(K\subset\mathbb R^n\) let \(K_\delta\) be the intersection of all closed halfspaces omitting at most volume \(\delta\) of \(K\), where \(0<\delta<|K|/2\).

**Theorem.** For every \(n\ge2\) there is a number \(a_n>0\) such that, for every convex body \(K\subset\mathbb R^n\) and every \(0<\delta\le a_n|K|\), if \(K_\delta\) is a positive homothetic copy of \(K\), then \(K\) is an ellipsoid. No symmetry, centering or smoothness is assumed. Equivalently, there is \(c_n<1\) such that homothety of ratio \(c>c_n\) implies the same rigidity.

The converse for ellipsoids holds by affine equivariance and rotational invariance of the ball. This concerns the [Schütt–Werner problem](https://doi.org/10.1007/BF01264033). [Werner and Ye, Theorem 2 and §5](https://arxiv.org/pdf/0911.0642) give a small-cut threshold depending on the body, without a smoothness hypothesis in Theorem 2. The point here is a single threshold for the relative cap volume in each dimension. It is not explicit, and we do not claim rigidity at arbitrary cut volumes. In particular this does not conflict with [planar nonsymmetric counterexamples](https://inmabb.criba.edu.ar/revuma/pdf/v69n1/v69n1a07.pdf#page=2).

We use the [local endpoint theorem](SMALL-CAPS.md): for fixed \(n\ge2\), there is a Hausdorff neighborhood of the unit ball in which homothety with ratio sufficiently close to one forces an ellipsoid, uniformly over this neighborhood, with no symmetry or smoothness hypothesis. The additional step here is a compactness theorem. We derive the limiting curvature equation by moving smooth test contacts to each approximant, not by using an asymptotic cap formula with unknown uniformity over the bodies. The limit is identified by the viscosity form of the Jörgens–Calabi–Pogorelov theorem.

## 2. Normalization and nondegenerate cut volumes

Suppose the conclusion fails along nonellipsoids \(K_i\) with \(\delta_i/|K_i|\to0\), and write
\[
          (K_i)_{\delta_i}=(1-c_i)p_i+c_i K_i,\qquad c_i>0 .
\]
For every direction the sharp cutting plane has a continuous height as a function of direction, by strict monotonicity of cap volume through the body's interior. Thus the floating body lies strictly inside \(K_i\), \(c_i<1\), and each boundary point of the floating body has an active defining plane by compactness. Also \(p_i\in\operatorname{int}K_i\): in every direction the translated scaled support is strictly smaller than the original.

Put each \(K_i\) in John position, writing \(B\) for the unit ball. The relative volume and ratio are unchanged since the cut volume rescales by the absolute determinant under affine transformations. Thus \(B\subset K_i\subset nB\), and the contact normals with the inner ball have zero in their convex hull by John's theorem. Also \(c_i\to1\). Indeed for any \(0<\tau<1\), every cap at depth \(\tau\) contains the ball obtained by taking the convex combination of a supporting point with \(B\), with weight \(\tau/(2n)\) on \(B\). Since \(\delta_i\to0\), the sharp heights are eventually at least \(h_{K_i}-\tau\ge(1-\tau)h_{K_i}\) in every direction. Thus \((1-\tau)K_i\subset(K_i)_{\delta_i}\) and \(c_i\ge1-\tau\) by volume. Conversely \(c_i\to1\) always gives \(\delta_i/|K_i|\le1-c_i^n\to0\). This also explains the equivalent formulation of the theorem.

Let
\[
 V(c)=\kappa_{n-1}\int_c^1 (1-v^2)^{(n-1)/2}\,dv,\qquad
 d_i=(\delta_i/V(c_i))^{1/n},\qquad e_i=1-c_i ,
\]
where \(\kappa_k\) is the unit \(k\)-ball volume. We have
\[
                            1\le d_i\le n.                       \tag{1}
\]
The upper bound is the averaged support inequality (3) of [the local endpoint proof](SMALL-CAPS.md), proved there by differentiating the Brunn–Minkowski comparison of caps at the ball, with no neighborhood assumption. For the lower bound take a John contact normal \(u\) with \(p_i\cdot u\le0\). The supporting normal at the contact point \(u\) is unique, since \(B\subset K_i\). Hence at its homothetic image the active plane necessarily has normal \(u\), and its height \(c_i+e_i p_i\cdot u\) is at most \(c_i\). Its outer cap of volume \(\delta_i\) contains a unit ball cap of volume at least \(V(c_i)\).

Pass to a subsequence such that \(K_i\to K\) in Hausdorff distance, \(p_i\to p\in K\), \(d_i\to d\in[1,n]\). Put \(L_i=K_i-p_i\), \(L=K-p\), \(H_i=h_{L_i}\), \(H=h_L\), using one-homogeneous extensions to \(\mathbb R^n\). We have \(H_i>0\) on the sphere, \(H_i\to H\) uniformly there and \(H\ge0\). We do not assume yet that \(0\in\operatorname{int} L\).

## 3. Moving test contacts and the limiting equation

For a \(C^2\) function \(\psi\) on a spherical patch put \(R_\psi=\nabla_S^2\psi+\psi I\). At any point \(u\) where \(\psi\) touches \(H\) from above or below on the sphere and \(R_\psi(u)>0\) as a matrix, we claim
\[
 \begin{array}{lll}
        H(u)^{n+1}\det R_\psi(u)\ge d^{2n} &\quad& \text{from above},\\
        H(u)^{n+1}\det R_\psi(u)\le d^{2n} && \text{from below}.
 \end{array}                                                     \tag{2}
\]
Here and below the tested body need not have a classical normal parametrization.

Make the contact strict by adding, respectively subtracting, \(|v-u|^4\) from the test, without changing its two-jet at \(u\). On a small fixed closed spherical neighborhood take an extremum of \(H_i-\psi\), a maximum in the upper case, minimum in the lower. It is interior for large \(i\), at points \(u_i\to u\); shifting \(\psi\) by that extremal value gives a test \(\psi_i\) touching \(H_i\) with the same inequality on the neighborhood. These shifts tend to zero. This step precedes evaluating any caps: the approximation error need not be small compared to \(e_i\).

Use orthonormal coordinates with \(u_i\) the last axis, frames converging to one for \(u\). On a fixed small chart of slopes \(w\in\mathbb R^{n-1}\), use the homogeneous expression
\[
       Q_i(w)=\sqrt{1+|w|^2}\,\psi_i\!\left((w,1)/\sqrt{1+|w|^2}\right).
\]
Then \(Q_i\) bounds \(H_i(w,1)\) from the corresponding side and agrees at zero. The \(Q_i\) converge in \(C^2\) there. Write
\[
     a_i=Q_i(0)=H_i(u_i),\qquad b_i=\nabla Q_i(0),\qquad
     R_i=D^2 Q_i(0)\longrightarrow R_\psi(u)>0,
\]
the last formula following by differentiating the homogeneous extension. In the chart the Hessians are uniformly positive after shrinking it. Set \(\tau_i=e_i a_i>0\). The cap of \(L_i\) at height \(a_i-\tau_i=c_i H_i(u_i)\) in direction \(u_i\) has volume at least \(\delta_i\) by the intersection definition.

We describe the local test cap. Write points as \((y,z)\) with \(z\) vertical. For fixed small \(\beta>0\) in the slope chart let
\[
       G_i(y)=\min_{|w|\le\beta}\{Q_i(w)-w\cdot y\}.
\]
Near \(y=b_i\) the minimizing slope is the unique interior solution of \(\nabla Q_i(w)=y\). By uniform strict convexity and \(C^2\) convergence,
\[
 G_i(b_i+\xi)=a_i-\tfrac12\xi^{\mathsf T}R_i^{-1}\xi+o(|\xi|^2)
\]
uniformly as \(\xi\to0\). The condition \(G_i(y)\ge a_i-\tau_i\) forces \(|y-b_i|\le C\sqrt{\tau_i}\). Indeed \(Q_i(w)\le a_i+b_i\cdot w+C|w|^2\); taking \(w\) along \(y-b_i\) of length \(\min\{\beta,|y-b_i|/(2C)\}\) first excludes large distances, then gives the bound. Thus the volume between the plane \(z=a_i-\tau_i\) and this graph above the plane is
\[
 \begin{split}
 U_i&=\int_{\mathbb R^{n-1}}(G_i(y)-a_i+\tau_i)_+\,dy\\
    &=C_n\sqrt{\det R_i}\,\tau_i^{(n+1)/2}(1+o(1)),\qquad
 C_n=\int_{\mathbb R^{n-1}}(1-|z|^2/2)_+\,dz .                    \tag{3}
 \end{split}
\]
This is the change \(\xi=\sqrt{\tau_i}\,R_i^{1/2}z\) and bounded convergence. The same constant occurs in \(V(1-e)\sim C_ne^{(n+1)/2}\), by the unit ball cap integral.

For an **upper** test, every point of \(L_i\) satisfies \(z\le H_i(w,1)-w\cdot y\le Q_i(w)-w\cdot y\) for all slopes in the chart. Hence \(\delta_i\le U_i\).

For a **lower** test we show \(\delta_i\ge U_i\). First \(x_i=(b_i,a_i)\) lies on the support face of \(L_i\) in direction \(u_i\). Indeed the homogeneous extension of \(\psi_i\) touches the convex function \(H_i\) from below at \(u_i\); its derivative, \(x_i\), is a subgradient there, hence a supporting point of \(L_i\). This supporting point has a **unique normal**: if another nonparallel direction supported there, \(H_i\) would agree with the linear function \(x_i\cdot v\) on their positive combinations, contradicting strict convexity of \(Q_i\) above its tangent plane on the slope chart. Antipodal normals are impossible for a body with interior. This argument applies also at the limiting lower test, giving the same uniqueness at \(x=\lim x_i\) for \(L\).

At \(c_i x_i\) an active defining plane of \((L_i)_{\delta_i}=c_i L_i\) exists and therefore has normal \(u_i\); thus the cap at height \(c_i H_i(u_i)\) has volume **equal** to \(\delta_i\). The whole region counted by \(U_i\) obeys \(z\le G_i(y)\le H_i(w,1)-w\cdot y\) in the chart. All remaining directions have a uniform strict slack near \(x_i\) for large \(i\), because the limiting contact has unique normal and \(H_i\to H\) uniformly. Since the test cap shrinks to \(x_i\), it belongs to \(L_i\) for large \(i\). This proves the asserted lower comparison.

Divide both comparisons by \(V(c_i)\), use (3) and \(\tau_i=e_i a_i\), and square to obtain (2). In particular the upper comparison still holds if \(a_i\to0\).

## 4. Interior and a two-homogeneous entire equation

In fact \(H>0\) on the sphere. If \(H(u_0)=0\), maximize \(H(v)-M|v-u_0|^2\) on the sphere for large \(M\). At a maximizer \(v_M\) the Lipschitz bound on \(H\) gives \(|v_M-u_0|\le C/M\) and \(H(v_M)\le C/M\). The upper test \(M|v-u_0|^2+\mathrm{const}\) there has
\[
    R_\psi(v_M)=(2M\,v_M\cdot u_0+H(v_M))I .
\]
It is positive with determinant \(O(M^{n-1})\), so the left side of the upper inequality in (2) is \(O(M^{-2})\), impossible.

We next show that
\[
                    F(x)=\tfrac12 H(x)^2
   \quad\text{solves}\quad \det D^2F=d^{2n}\quad\text{on }\mathbb R^n       \tag{4}
\]
in the convex viscosity sense. It is convex by \(H\ge0\), positively two-homogeneous, and comparable to \(|x|^2\). The convention is that convex \(C^2\) upper tests have Hessian determinant at least \(d^{2n}\), and convex lower tests at most \(d^{2n}\).

First consider a two-homogeneous \(C^2\) test \(Q\) near a unit vector \(u\). It is positive there; put \(\psi=\sqrt{2Q}\) on the spherical patch, with homogeneous extension of degree one. If \(Q\) touches \(F\) then \(\psi\) touches \(H\) from the same side. In radial and tangential blocks,
\[
 D^2 Q(u)=
 \begin{pmatrix}
 \psi^2&\psi(\nabla_S\psi)^{\mathsf T}\\
 \psi\nabla_S\psi&\nabla_S\psi(\nabla_S\psi)^{\mathsf T}+\psi R_\psi
 \end{pmatrix},\qquad
 \det D^2 Q(u)=\psi^{n+1}\det R_\psi.
\]
Thus (2) gives (4) on tests of positive definite Hessian. For an upper test the Hessian is automatically positive semidefinite by convexity of \(F\) and the contact. If necessary perturb the test by \(\varepsilon|\operatorname{proj}_{u^\perp}x|^2\) from above: the radial block is positive and this makes the Schur complement positive definite. Then let \(\varepsilon\downarrow0\). Lower tests of singular semidefinite Hessian already satisfy the required inequality.

To pass to an arbitrary convex \(C^2\) test \(q\) at a nonzero point, we may rescale the contact to \(u\in S\) by two-homogeneity, preserving Hessians. For an upper test, the function \(s\mapsto q(su)/s^2\) has a local minimum at 1; for a lower test it has a local maximum. By adding, respectively subtracting, \(\varepsilon|x-u|^2\) we may make that extremum nondegenerate, passing to the limit afterwards. In the lower case assume \(D^2 q(u)>0\), as otherwise the original inequality is immediate, and take \(\varepsilon\) small enough to keep positivity. For \(v\) near \(u\) let \(s(v)\) be the nearby minimizing or maximizing critical point of \(q(sv)/s^2\). It is \(C^1\) by the implicit function theorem. Set
\[
                Q(tv)=t^2 q(s(v)v)/s(v)^2,\qquad |v|=1.
\]
The optimized value is \(C^2\) since its first derivative omits the derivative of the critical variable by stationarity. By homogeneity of \(F\), near \(u\) this gives \(F\le Q\le q\) for an upper test, or \(F\ge Q\ge q\) for a lower test, with all equal at \(u\). In the upper case \(0\le D^2Q(u)\le D^2q(u)\); in the lower case \(D^2 Q(u)\ge D^2q(u)>0\). Hence the determinant comparisons for \(Q\) imply the required ones for \(q\).

Finally at zero a touching test has value and gradient zero since \(F=O(|x|^2)\). Its homogeneous quadratic Taylor term \(P\) is a global upper or lower bound for \(F\) by scaling along every ray. In the upper case \(P\) is positive definite; for the lower case we can again assume this. Multiply \(P\) by the maximum of \(F/P\) on the sphere in the upper case (a factor at most 1), or by the minimum in the lower case (a factor at least 1). The new test has nonzero contact and stays on the required side, so the just-proved determinant inequality implies that for \(P\). This finishes (4), including the origin.

By the entire convex viscosity version of the Jörgens–Calabi–Pogorelov theorem, [Caffarelli–Li, *An Extension to a Theorem of Jörgens, Calabi, and Pogorelov* (2003), Theorem 1.1 and §2](https://sites.math.rutgers.edu/~yyli/2001d.pdf#page=2), the function \(F/d^2\), with Hessian determinant 1 in this sense, is a quadratic polynomial. It is two-homogeneous and positive off zero. Thus \(H\) is the support function of an ellipsoid centered at zero, and \(K\) is an ellipsoid centered at \(p\).

Applying a single fixed affine transformation taking this limit to \(B\) brings all sufficiently late \(K_i\) into the neighborhood of the [local endpoint theorem](SMALL-CAPS.md). Since \(c_i\to1\), those bodies are ellipsoids, contradicting their choice. This proves the theorem.
