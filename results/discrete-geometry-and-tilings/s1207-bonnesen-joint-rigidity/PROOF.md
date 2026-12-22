# Bonnesen joint rigidity for analytic bodies of revolution

**Theorem.** Let \(d\ge3\), and let \(K_1,K_2\subset\mathbb R^d\) be convex bodies of revolution about parallel axes, with real-analytic support functions and positive support curvature tensors. If they have the same hyperplane projection volumes and the same maximal parallel section volumes in every direction, then \(K_2\) is a translate of \(K_1\) or of \(-K_1\). In fact, for each of the two data it suffices to have equality along distinct tilt angles tending to the common axis direction, with the two sequences allowed to differ. There is no near-ball or harmonic bandwidth restriction.

This is a scoped positive answer to the joint-reconstruction problem attributed to Bonnesen (1929) in [Nazarov–Ryabogin–Zvavitch, Mathematika 2013, p. 2](https://arxiv.org/pdf/1112.3976#page=2) and restated as Problem 2 of [Alfonseca–Nazarov–Ryabogin–Yaskin, p. 22](https://www.math.kent.edu/~ryabogin/ObszorFedjaVlad.pdf#page=22). Theorem 2 of the 2013 paper gives noncongruent rotational examples in each even dimension at least four, using localized smooth perturbations, not real-analytic supports. [Ryabogin–Zvavitch, Archiv Math. 2004, §§2–3](https://www.math.kent.edu/~ryabogin/Reconstruction_final.pdf) give the brightness reconstruction for *origin-symmetric* bodies of revolution using the corresponding curvature ODE. The earlier finite-odd-bandwidth near-ball theorem uses the highest harmonic at the ball. Here the mechanism uses the first nonzero latitude jets at a general equator, so covers infinite harmonic bandwidth and arbitrary distance from the ball in the rotational class. No claim concerns unrestricted bodies in dimension three or all smooth bodies of revolution.

## 1. Brightness and the constrained equatorial germ

Translate the axis lines to a common line of direction \(e\in S^{d-1}\), and write a zonal support as \(h(t)\) with \(t=e\cdot\nu\) for the normal \(\nu\). An axial translation changes only its linear term; normalize \(h'(0)=0\) in each body. Put \(m=d-1\) and \(B=h-th'\). The support curvature tensor has eigenvalues \(B\) with multiplicity \(m-1\), and \(B+(1-t^2)h''\) once, by \(\nabla_S^2 t=-tI\) and \(|\nabla_S t|^2=1-t^2\). Its area density is
\[
 f_h(t)=B(t)^m-\frac{1-t^2}{mt}\frac{d}{dt}B(t)^m,                 \tag{1}
\]
with the continuous interpretation at zero. Brightness determines the even part of \(f_h\) by Cauchy's projection formula and injectivity of the cosine transform on even measures. Projection volume itself is an analytic function of the normal for analytic \(f_h\): in a local analytic family of rotations move the direction to a fixed direction and integrate the rotated \(f_h\) against the fixed cosine kernel. Analyticity is uniform on the compact integration sphere. Thus equality on the sequence of tilts already implies equality of the brightness everywhere, by the one-variable analytic identity principle and rotational symmetry.

Equation (1) shows that the two even parts of \(B^m\) coincide. In fact (1) preserves parity, and a difference \(g\) with \(g-(1-t^2)g'/(mt)=0\) has the form \(c(1-t^2)^{-m/2}\) on \(0<t<1\). The boundedness at \(1\) forces \(c=0\). Here \(B\) is bounded at the pole since the rotational support is smooth and its meridian derivative vanishes at the pole (equivalently \(B\) is a tangential curvature radius). Denote the common even part by \(\chi(t)\). In particular all compared supports have the same \(R=h(0)>0\) and the same \(A=h(0)+h''(0)>0\): if \(w\) is the odd part, then \(w=O(t^3)\) by translation normalization, so the constant and quadratic Taylor coefficients of \(\chi\) come entirely from the respective even parts of \(B\). The origin is at the axial height of the maximal-radius transverse disk after this normalization; hence \(R>0\).

For a small-latitude analytic germ, we can vary the odd part \(w\) while keeping this prescribed \(\chi\). Write \(\psi_w=(1-t\partial_t)w\). The even part of \(B\) must be the positive analytic solution \(C(t,p)\) with \(p=\psi_w(t)\) of
\[
 \tfrac12\big[(C+p)^m+(C-p)^m\big]=\chi(t),\qquad C(0,0)=R .        \tag{2}
\]
Indeed the derivative with respect to \(C\) is \(mR^{m-1}\ne0\) at the base point, and the resulting \(C\) is even separately in \(t,p\). Let \(h_w=w+(1-t\partial_t)^{-1} C(t,\psi_w(t))\), where the inverse acts on even germs by dividing the degree-\(j\) coefficient by \(1-j\). This is a joint analytic germ, including on any fixed compact two-parameter set of \(w\)'s in a finite span of given odd germs: shrink the latitude interval so \((t,\psi_w(t))\) stays in the common implicit-function neighborhood. The two actual endpoints have these germs by (2). Every germ \(h_w\) has the same \(R,A\), and \(h_{-w}(t)=h_w(-t)\).

For odd directions \(u,v\) whose first nonzero Taylor degrees are \(D,E\ge3\), and \(w=\lambda u+\tau v\) with \(|\lambda|,|\tau|\le1\), differentiation gives
\[
 \partial_u h_w=u+O(t^{D+3}),\qquad
 \partial_v h_w=v+O(t^{E+3}),\qquad
 \partial_{uv} h_w=O(t^{D+E}).                                    \tag{3}
\]
Here \(\partial_u,\partial_v\) differentiate the two parameters of the family. For the first two bounds use \(C_p(t,\psi_w)=O(t^3)\) by evenness in \(p\); for the third use \(C_{pp}\psi_u\psi_v=O(t^{D+E})\). The even-germ inverse preserves the order of vanishing. All bounds and their differentiated Taylor versions are uniform on the parameter square.

## 2. Axis-tilt section Hessian

Use the tilt parameter \(a\) near zero and write \(n\cdot e=\sqrt{1-a^2}\). Identify the equators \(S^{d-1}\cap n^\perp\) by a rotation so that \(\theta\cdot e=aX\) for a fixed coordinate \(X\) on the equator sphere \(S^{m-1}\). In this section \(z\) denotes the height in direction \(n\), not the latitude. If
\[
  \Phi(\beta)=\sqrt{1+\beta^2}\,
          h_w\left(\frac{aX+\sqrt{1-a^2}\,\beta}{\sqrt{1+\beta^2}}\right),
\]
the section at height \(z\), considered as a body in \(n^\perp\), has support
\[
               b=\Phi(\beta)-z\beta,\qquad \Phi_\beta(\beta)=z.      \tag{4}
\]
For an actual body this follows by evaluating the homogeneous support function at \(\theta+\beta n\): the support point provided by its gradient has height \(z\) and attains the upper bound. The derivative \(\Phi_{\beta\beta}=A>0\) at \(a=z=\beta=0\), uniformly in \(X,w\), so the small branch is valid by the implicit function theorem. For intermediate parameter values only a local support \(b\) on the equator is needed. It is analytic in the parameters and \(X\), close to the constant \(R\) in every fixed sphere derivative norm, and its curvature tensor stays positive. Thus its section volume \(V(a,z;w)\) is defined by the ordinary support determinant volume formula. All estimates below are uniform on the parameter square; Taylor estimates involving \(X\) also hold in \(C^2\) on the equator by joint analyticity in a neighborhood of the compact \(X\)-interval.

At \(a=z=0\), \(b=R\), \(b_z=-\beta=0\), and \(b_{zz}=-1/A\) by (4). Thus \(V_z=0\) and \(V_{zz}=-|S^{m-1}|R^{m-1}/A<0\), so its nearby stationary height \(z_*(a;w)\) is unique and analytic. By \(X\mapsto-X\), \(V\) and this height are even in \(a\); hence \(z_*=O(a^2)\). For either actual body this local critical value is its global maximal section for sufficiently small tilt: at \(a=0\) its unique maximal disk has height zero (strictly concave meridian radius, largest horizontal support radius). Section volumes are continuous in direction and height by plane parametrization and dominated convergence, since the intersection of the boundary with any hyperplane has zero measure in that plane by strict convexity. Compactness of possible heights makes all maximizing heights tend to zero. Write \(M(a;w)=V(a,z_*(a;w);w)\). Replacing \(w\) by \(-w\) reflects \((X,\beta,z)\) to \((-X,-\beta,-z)\) in (4), so \(M(a;w)=M(a;-w)\), including for intermediate germs.

At the optimizing height, \(\Phi_\beta(0)=(A-R)aX+O(a^2)\) and \(z_*=O(a^2)\). It follows uniformly that
\[
 \beta=-\frac{A-R}{A}aX+O(a^2),\qquad
 \mu:=\frac{aX+\sqrt{1-a^2}\,\beta}{\sqrt{1+\beta^2}}
       =\frac RA aX+O(a^2).
\]
Write \(u(t)=u_Dt^D+O(t^{D+1})\), \(v(t)=v_Et^E+O(t^{E+1})\), and \(c_u=D u_D(R/A)^{D-1}\), \(c_v=E v_E(R/A)^{E-1}\). Equation (3) and \(\mu_\beta=1+O(a^2)\) imply
\[
 \Phi_{u\beta}=c_u a^{D-1}X^{D-1}+O(a^D),\quad
 \Phi_{v\beta}=c_v a^{E-1}X^{E-1}+O(a^E),\quad
 \Phi_{uv}=O(a^{D+E}).
\]
In subscripts \(u,v\) here and below the derivatives are in the parameters of \(h_w\), taken at fixed \(a,z\) unless the maximizing height has already been inserted into \(M\). Implicit differentiation of (4) gives
\[
 b_u=\Phi_u=O(a^D),\quad b_z=O(a),\quad b_{uz}=\Phi_{u\beta}/\Phi_{\beta\beta},\quad
 b_{uv}=\Phi_{uv}-\Phi_{u\beta}\Phi_{v\beta}/\Phi_{\beta\beta}.
\]
The support-volume first variation is integration against the area density of \(b\), equal to \(R^{m-1}+O(a)\) since \(b=R+O(a)\) in \(C^2\). The second variation contributes at most \(C\|b_u\|_{C^2}\|b_v\|_{C^2}=O(a^{D+E})\), and similarly \(O(a^{D+1})\) for the \(u,z\) second-variation term. This follows directly by differentiating the support determinant integral at supports with uniformly bounded curvature tensors. Hence, letting \(\mathbb E\) denote uniform equator expectation, \(S_0=|S^{m-1}|\), and \(c_0=S_0 R^{m-1}/A\),
\[
 \begin{split}
 V_{uv}&=-c_0 c_u c_v\,\mathbb E[X^{D+E-2}]\,a^{D+E-2}
                       +O(a^{D+E-1}),\\
 V_{uz}&=c_0 c_u\,\mathbb E[X^{D-1}]\,a^{D-1}+O(a^D),\\
 V_{vz}&=c_0 c_v\,\mathbb E[X^{E-1}]\,a^{E-1}+O(a^E),\qquad
 V_{zz}=-c_0+O(a).
 \end{split}
\]
Finally \(M_{uv}=V_{uv}-V_{uz}V_{vz}/V_{zz}\) at the optimum, by differentiating its scalar stationary equation. Therefore
\[
 M_{uv}(a;w)=
 -c_0 c_uc_v\,\operatorname{Cov}(X^{D-1},X^{E-1})\,a^{D+E-2}
 +O(a^{D+E-1}).                                                     \tag{5}
\]
Its leading coefficient is independent of \(w\) throughout the parameter square. It is nonzero: \(D-1,E-1\) are positive even integers, and both are strictly increasing powers of the nonconstant variable \(X^2\) on \(S^{m-1}\), \(m\ge2\).

## 3. Reconstruction

Let \(w_1,w_2\) be the actual normalized odd latitude supports and take \(u=(w_1+w_2)/2,\ v=(w_1-w_2)/2\). If both are nonzero germs, their first nonzero orders \(D,E\) are finite by analyticity. Integrate \(M_{uv}(a;\lambda u+\tau v)\) over the square \([-1,1]^2\). The four-corner difference, using evenness in \(w\), is \(2[M(a;w_1)-M(a;w_2)]\). By (5) its leading coefficient is four times the nonzero coefficient there. Thus the two actual maximal sections differ for every sufficiently small positive \(a\), contradicting equality on their tilt sequence.

So \(w_1=w_2\) or \(w_1=-w_2\) as germs, and the same then holds globally by real-analytic continuation in latitude. Reflect one body if necessary to match the odd parts. The shared \(\chi\) and shared odd part of \(B\) then give equal even parts of \(B\) at every latitude: the map \(C\mapsto[(C+\psi)^m+(C-\psi)^m]/2\) is strictly increasing for \(C>|\psi|\), and both positive curvature radii \(B(t),B(-t)\) require that inequality. Hence \(h_1-th_1'=h_2-th_2'\), and the difference is linear, already removed by normalization. Restoring the translations proves the stated rigidity.