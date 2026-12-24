# Hall's acute-triangle conjecture: a strong local maximum in every dimension

For \(d\ge2\), let \(B=B_1(0)\subset\mathbb R^d\) be the unit ball, \(\kappa_j=|B_1^{\,j}|\), and let \(p(E)\) be the probability that three independent uniform points of a bounded measurable set \(E\) of positive volume make an acute triangle. There are constants \(c_d,\epsilon_d>0\) such that, whenever \(E\) has centroid \(0\), volume \(\kappa_d\), and \(B_{1-\epsilon_d}\subseteq E\subseteq B_{1+\epsilon_d}\) up to null sets, one has
\[
p(B)-p(E)\ \ge\ c_d\int_{E\triangle B}\big||x|-1\big|\,dx.
\tag{1}
\]
Thus equality in \(p(E)\le p(B)\) occurs only when \(E=B\) a.e. In particular the ball is a strict local maximizer among convex bodies in Hausdorff distance, modulo similarities, in every dimension. For a centered radial subgraph with radial function \(\rho\), the right side bounds \(c'_d\|(\rho^d-1)/d\|_2^2\). The theorem requires no smoothness, convexity or star-shapedness in the displayed shell statement.

**Scope.** Glen Hall, [*Acute triangles in the n-ball*, J. Appl. Probab. 19 (1982), 712–715](https://doi.org/10.2307/3213533), calculated the probability for balls and proposed their global optimality among convex domains, as stated in Gabriel Khan's [*Hall's conjecture on extremal sets for random triangles*, J. Geom. Anal. 30 (2020), 3413–3457, §1.1](https://arxiv.org/pdf/1704.05913#page=2). Khan's Theorems 1–3 prove weak local optimality in dimensions 2 and 3 and strong Hausdorff-local optimality in dimension 2. His second variation separates a boundary-pair autocorrelation by spherical modes; see [§1.3 and §3](https://arxiv.org/pdf/1704.05913#page=4). He explicitly discusses the unproved extension to higher dimensions after §3 and after §4. The new ingredients here are the positive cap-overlap decomposition, a uniform all-degree gap from one beta integral, and a uniform finite-shell proof of strong local maximality. A targeted literature check found neither a strong Hausdorff-local \(d\ge3\) theorem nor a weak-local \(d\ge4\) theorem. The global conjecture, and the variant for arbitrary maximum-angle thresholds, are not asserted.

## 1. The boundary-pair kernel

For \(x,y,z\in\mathbb R^d\) let \(H(x,y,z)\) sum the three indicators that an inner product of the two edge vectors at the corresponding vertex is negative. For Lebesgue-a.e. triple this is the indicator that the triangle is not acute; collinear, coincident and right triples have measure zero. Write \(F(E)=\int_{E^3}H\), so \(p(E)=1-F(E)/|E|^3\).

Use probability surface measure \(\sigma\) on \(S^{d-1}\), with \(\omega=d\kappa_d\) its unnormalized area. For distinct unit vectors \(u,v\) and \(s=(1-u\cdot v)/2\), let
\[
 K(u,v)=\int_B H(u,v,z)\,dz,\quad
 A(s)=\kappa_{d-1}\int_{\sqrt{s}}^1(1-t^2)^{(d-1)/2}\,dt,\quad
 W(s)=\tfrac12\kappa_d s^{d/2}.
\]
The obtuse-angle tests at \(u,v\) each cut a cap of \(B\) at distance \(\sqrt s\), and so contribute \(2A(s)\). The test at \(z\) cuts the ball with center \(c=(u+v)/2\) and radius \(\sqrt s\). If \(c=m e\), \(m=\sqrt{1-s}>0\), its intersection with \(B\) is the half of this smaller ball where \(z\cdot e\le m\), plus the cap of \(B\) where \(z\cdot e\ge m\). Indeed, on the first side \(|z-c|^2\le s\) implies \(|z|^2=|z-c|^2+2m z\cdot e-m^2\le1\), and on the second side the reverse containment follows by rearranging this identity. The antipodal value follows directly or by continuity. Therefore
\[
 K(u,v)=2A(s)+A(1-s)+W(s).
\tag{2}
\]
The diagonal has \((\sigma\times\sigma)\)-measure zero and its value does not affect the operator.

The kernel \(A(s)\) is positive semidefinite: \(2A(s)=|(B+u)\cap(B+v)|\), the overlap of unit balls centered at separation \(2\sqrt s\). This follows by bisecting their intersection along the perpendicular bisector. Thus the quadratic form of \(2A\) is \(\int_{\mathbb R^d}|\int_{S^{d-1}}\mathbf1_{B+u}(x)f(u)\,d\sigma(u)|^2dx\).

## 2. A uniform gap above the translation mode

Let \(\lambda_l(J)\) denote the eigenvalue of a zonal integral kernel \(J\), with measure \(\sigma\), on spherical harmonics of degree \(l\). Put \(a=(d-1)/2\), \(b=d/2\). The variable \(s\) has density \(s^{a-1}(1-s)^{a-1}/\mathrm B(a,a)\) for fixed \(u\) and \(\sigma\)-uniform \(v\). The Funk–Hecke multiplier is the integral against the zonal polynomial \(R_l(1-2s)\) normalized at \(s=0\). Its Jacobi Rodrigues formula is
\[
 R_l(1-2s)=\frac{1}{(a)_l\,s^{a-1}(1-s)^{a-1}}
  \left(\frac d{ds}\right)^l[s^{a+l-1}(1-s)^{a+l-1}],
\]
where \((a)_l\) is the rising factorial. This also holds on \(S^1\): \(R_l(\cos\theta)=\cos(l\theta)\) are the normalized Jacobi polynomials with both parameters \(-1/2\).

For \(s^b\), \(l\) integrations by parts yield
\[
 \lambda_l(s^b)=(-1)^l (b)_{\underline l}\,
 \frac{\mathrm B(a+b,a+l)}{(a)_l\,\mathrm B(a,a)}.
\tag{3}
\]
Here \((b)_{\underline l}=b(b-1)\cdots(b-l+1)\). All endpoint terms vanish: at 0 their combined power is at least \(a+b>0\), and at 1 the vanishing factor has power at least \(a>0\). The final integrand is integrable, and an integer power has the usual zero when \(l>b\). Write \(W_1=-\lambda_1(W)>0\). For every \(l\ge2\),
\[
 \frac{|\lambda_l(W)|}{W_1}
 =\prod_{j=1}^{l-1}\frac{|b-j|}{2a+b+j}
 \ \le\ \eta_d:=\frac{d-2}{3d},
\tag{4}
\]
since the first factor equals \(\eta_d\) and the rest are <1.

Reflection \(s\mapsto1-s\) multiplies the degree-\(l\) eigenvalue by \((-1)^l\). With \(A_1=\lambda_1(A)>0\), (2) and positivity of \(A\) therefore give \(\lambda_1(K)=A_1-W_1\) and \(\lambda_l(K)\ge-\eta_d W_1\) for all \(l\ge2\). Explicitly, since \(A'(s)=-\kappa_{d-1}(1-s)^a/(2\sqrt s)\), one integration by parts gives
\[
 A_1=\frac{\kappa_{d-1}\mathrm B(a+\tfrac12,2a+1)}{2a\,\mathrm B(a,a)},\qquad
 W_1=\frac{\kappa_d b\,\mathrm B(a+b,a+1)}{2a\,\mathrm B(a,a)}.
\]
The ratio \(D_d=W_1/A_1\) is
\[
 D_d=\sqrt\pi\left(\frac{\Gamma((d+1)/2)}{\Gamma(d/2)}\right)^2
            \frac{\Gamma(d-\tfrac12)}{\Gamma(d)}.
\]
Here \(D_2=\pi^2/8>1\), \(D_3=3/2\), \(D_4=45\pi^2/256>3/2\), and \(D_{d+2}/D_d=(d+1)(d^2-\tfrac14)/d^3>1\) for \(d\ge2\). For \(d=2\), \(\eta_d=0\); for \(d\ge3\), \(1-\eta_d>2/3\). Consequently
\[
 h:=-\lambda_1(K)>0,\qquad
 g:=(1-\eta_d)W_1-A_1>0,\qquad
 \lambda_l(K)-\lambda_1(K)\ge g\quad(l\ge2).
\tag{5}
\]

## 3. Uniform second order expansion in a measurable shell

Define \(G(x)=\int_{B^2}H(x,y,z)dy\,dz\). It is radial and \(C^1\) near the unit sphere. To see the regularity, integrate in \(z\). With \(v=(y-x)/|y-x|\), the angle test at \(x\) gives the ball halfspace volume \(C(v\cdot x)\), where \(C(t)=|\{z\in B:z_1<t\}|\) is \(C^1\) on \(\mathbb R\) (its derivative is the cross-section \(\kappa_{d-1}(1-t^2)_+^{(d-1)/2}\)). The test at \(y\) gives \(C(-v\cdot y)\). The integral for the test at \(z\) equals that for the test at \(y\) by exchanging \(y,z\). Away from \(x=y\), the differentiated integrands in \(x\) are bounded locally by \(C_d(1+|x-y|^{-1})\). Their integral over \(|x-y|<\alpha\) tends to zero uniformly for bounded \(x\), since \(d\ge2\); away from this ball the derivatives are continuous. One may integrate the derivative along any straight segment in \(x\) for a.e. \(y\) (the exceptional segment is null), then use Fubini and the uniform bound. This identifies the continuous integrated derivative as that of \(G\).

For any measurable \(E\) within a thin shell around \(B\), use volume coordinate \(t=(r^d-1)/d\), where \(r=|x|\) and \(r^{d-1}dr=dt\). Write \(r(t)=(1+dt)^{1/d}\) and
\[
 \Delta(u,t)=\mathbf1_E(r(t)u)-\mathbf1_{\{t<0\}},\quad
 w(u)=\int\Delta(u,t)dt,\quad m(u)=\int t\Delta(u,t)dt,\quad
 a_*(u)=\int|\Delta(u,t)|dt,\quad M=\int m\,d\sigma .
\]
The \(t\)-integrals are over \([-1/d,\infty)\), and a shell of thickness tending to zero in \(r\) means \(\Delta\) is supported in \(|t|\le\delta\) with \(\delta\to0\). We may take \(\delta<1/(2d)\). On \(t>0\), \(\Delta\) is 0 or 1, and on \(t<0\) it is 0 or \(-1\), so \(m=\int |t|\,|\Delta|dt\). If \(p_+,p_-\) are the two masses on these half-lines, filling closest to zero minimizes this moment, so \(m\ge(p_+^2+p_-^2)/2\). Since \(w=p_+-p_-\) and \(a_*=p_++p_-\), this gives
\[
 \|w\|_2^2\le2M,\qquad \|a_*\|_2^2\le4M.
\tag{6}
\]
In the radial subgraph case \(m=w^2/2\) pointwise.

Expand \(F(E)\) by inserting \(\mathbf1_B+\Delta\) in all three factors. Assume \(|E|=\kappa_d\), so \(\int w=0\). The linear term becomes \(3\omega G_r'(1)M+o_{\delta\to0}(M)\), because \(r(0)=r'(0)=1\) and \(G(r(t))=G(1)+G_r'(1)t+o(|t|)\) with uniform remainder. The quadratic term is
\[
 3\omega^2\langle w,Kw\rangle +o_{\delta\to0}(M).
\]
Indeed \((x,y)\mapsto\int_B H(x,y,z)dz\) is continuous wherever \(x\ne y\): for such a pair the zero sets in \(z\) of the three angle tests are two hyperplanes and a sphere, hence null; dominated convergence applies. On pairs \(|u-v|\ge\alpha\) its perturbation from \(K(u,v)\) at \(r(t)u,r(t')v\) is uniformly small as \(\delta\to0\). On the omitted angular cap it remains bounded, and the cap has \(\sigma\)-measure tending to zero uniformly in \(u\) as \(\alpha\downarrow0\). Thus the integral of the radial-uniform absolute error in each row tends to zero, and the error is \(o(1)\|a_*\|_2^2\) by symmetry and \(2a_*(u)a_*(v)\le a_*(u)^2+a_*(v)^2\). The cubic term is \(O(\|a_*\|_1^3)=O(\delta M)\) by \(a_*\le2\delta\), Cauchy–Schwarz, and (6). Altogether, uniformly over all such \(E\),
\[
 F(E)-F(B)=3\omega G_r'(1)M+3\omega^2\langle w,Kw\rangle+o_\delta(M).
\tag{7}
\]

This expansion did not use the centroid. Apply (7) to \(B+\tau e\) for a fixed unit \(e\). Its radial function is \(1+\tau(u\cdot e)+O(\tau^2)\) uniformly, hence \(w=\tau(u\cdot e)+O(\tau^2)\), and \(M=\|w\|_2^2/2\). By translation invariance of \(F\), division by \(\tau^2\) and passage to zero prove the exact identity \(G_r'(1)/(2\omega)=-\lambda_1(K)=h\).

Now suppose the centroid is 0. In polar coordinates, \(0=\int u\int r(t)\Delta(u,t)dt\,d\sigma(u)\), giving \(\big|\int u\,w\,d\sigma\big|\le C_dM\) because \(|r(t)-1|\le C_d|t|\). Also \(M\le\delta\|a_*\|_1\le2\delta\sqrt M\), so if \(\Pi_1\) denotes projection on degree-one harmonics then \(\|\Pi_1 w\|_2^2\le C_d\delta^2 M\); here \(\int u_i u_jd\sigma=\mathbf1_{i=j}/d\). The degree-zero projection is exactly zero. Using (5) and (6), the quadratic expression in (7) satisfies
\[
 \begin{split}
 2hM+\langle w,Kw\rangle
 &=h(2M-\|w\|_2^2)+\langle w,(K-\lambda_1(K)I)w\rangle\\
 &\ge h(2M-\|w\|_2^2)+g(\|w\|_2^2-\|\Pi_1w\|_2^2)\\
 &\ge 2\min(h,g)M-O_d(\delta^2 M).
 \end{split}
\]
Equation (7) now gives \(F(E)-F(B)\ge c_d'M\) for a sufficiently thin shell. Finally \(\int_{E\triangle B}||x|-1|dx=\omega\int\int |r(t)-1|\,|\Delta|dt\,d\sigma\asymp_d M\), proving (1).

For the Hausdorff statement, normalize the volume of the convex body and translate it so that it is within \(\epsilon\) of \(B\). Support functions give \(B_{1-\epsilon}\subseteq E\subseteq B_{1+\epsilon}\). Its centroid is \(O_d(\epsilon)\) from the origin, by integrating over the symmetric difference of volume \(O_d(\epsilon)\) inside \(B_{1+\epsilon}\). Translating to the centroid only enlarges the two-sided shell by \(O_d(\epsilon)\). Convex bodies equal a.e. are equal, and \(p\) is invariant under similarities. This proves the claimed strict local result without any neighborhood-size assertion uniform in dimension.
