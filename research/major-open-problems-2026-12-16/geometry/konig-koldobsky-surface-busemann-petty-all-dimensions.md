# The surface-area Busemann–Petty comparison fails in every dimension at least three

**Theorem.** For every integer \(n\ge3\) there are origin-symmetric \(C^\infty_+\) convex bodies of revolution \(K,L\subset\mathbb R^n\) such that
\[
\mathcal H^{n-2}(\partial K\cap H)<\mathcal H^{n-2}(\partial L\cap H)
\quad\text{for every linear hyperplane }H,\qquad
\mathcal H^{n-1}(\partial K)>\mathcal H^{n-1}(\partial L).
\]
The same-axis examples can be chosen arbitrarily close to one fixed circular cylinder. The two bodies are not compared against a ball.

This is the literal real surface-area analogue proposed by König–Koldobsky, [*On the maximal perimeter of sections of the cube*](https://arxiv.org/pdf/1806.08659#page=2), Introduction, and already described in the [2018 Oberwolfach report, PDF p.33](https://ems.press/content/serial-article-files/46776#page=33). Their Theorem 12 (Adv. Math. 346 (2019), 773–804; [arXiv PDF p.20](https://arxiv.org/pdf/1806.08659#page=20)) supplies cube-versus-ball counterexamples for \(n\ge14\). A targeted check of work citing this question and of later searches by its title/terms found no counterexample in the dimensions 3–13. The recent [survey on extremal sections and projections, p.8](https://www.math.cmu.edu/users/ttkocz/mypapers/mathematics/sec-proj-surv.pdf#page=8) still records their \(n\ge14\) bound. This is not the classical section-volume problem (positive in 3 and 4), the isomorphic comparison question, or the complex variant.

## 1. The family and the exact cancellation on a vertical section

Use axial coordinate \(z\) and transverse radius \(r=|w|\) in \(\mathbb R\times\mathbb R^{n-1}\). Put \(h=2\), \(c_0=3/4\), \(\theta=1/100\), and, for \(c\) near \(c_0\), set
\[
 \eta=\sqrt{1+c^2}-c,\quad
 e(c)=\sqrt{\eta/c}\,[1+\theta(c-c_0)],\quad
 d(c)=ce(c)/\eta,\quad b(c)=(\eta^{-1}-1)e(c).
\]
For a small positive \(\lambda\), write \(\delta=\lambda d(c)\),
\(J_m(\delta)=\int_{1-\delta}^1 r^{m-1}\,dr\), and define
\[
 z_0=h-(\eta/c)J_{n-2}(\delta),\qquad z_1=z_0+\delta/c,\qquad
 C(c,\lambda)=\{r\le1,\ |z|\le z_1,\ r+c|z|\le 1+cz_0\}.
 \tag{1}
\]
These are origin-symmetric convex bodies of revolution. Their side persists to \(|z|=z_0\), and the conical chamfer reaches the cap of radius \(1-\delta\) at \(|z|=z_1\). Uniformly with one \(c\)-derivative,
\[
 z_0=h-\lambda e+O(\lambda^2),\qquad z_1=h+\lambda b+O(\lambda^2).
 \tag{2}
\]
Write \(\sigma_j=\mathcal H^j(\mathbb S^j)\), including \(\sigma_0=2\). The surface area in an \(m\)-dimensional ambient axis-containing restriction, \(m\ge2\), divided by \(2\sigma_{m-2}\), is
\[
 z_0+\frac{(1-\delta)^{m-1}}{m-1}
       +\frac{\sqrt{1+c^2}}{c}J_{m-1}(\delta)
 =z_0+\frac1{m-1}+\frac{\eta}{c}J_{m-1}(\delta).
 \tag{3}
\]
This is the sum of the cylindrical side, two caps and both frusta, using arclength factor \(\sqrt{1+c^2}\) along the chamfer meridian. For \(m=n-1\) it is exactly \(h+1/(n-2)\), independent of \(c\). For \(m=n\), the difference from \(h+1/(n-1)\) is
\[
\frac{\eta}{c}(J_{n-1}-J_{n-2})
 =-\frac{\eta}{c}\int_{1-\delta}^{1}(1-r)r^{n-3}\,dr
 =-\frac{\lambda^2}{2}[1+\theta(c-c_0)]^2+O_{n,C^1}(\lambda^3).
 \tag{4}
\]
Thus the full surface area strictly decreases with \(c\) on a sufficiently short fixed interval \(I=[c_0,c_0+\gamma]\) for all sufficiently small \(\lambda>0\). We prove that all section surface areas are nondecreasing there. The interval and smallness of \(\lambda\) can depend on \(n\).

## 2. Section surface area away from grazing

Parameterize a nonhorizontal central hyperplane by a unit axial-meridian coordinate \(x\) in the hyperplane with \(z=sx\), \(0<s\le1\), and a transverse radius \(v\) in its remaining \(n-2\) coordinates. Put \(t=(1-s^2)/s^2\), so \(r^2=(1-s^2)x^2+v^2=t z^2+v^2\). Vertical is \(t=0\); if the unit normal forms angle \(\alpha\) with the original \(z\)-axis, \(t=\cot^2\alpha\). The grazing angle for the unchamfered cylinder is \(t_*=h^{-2}=1/4\). Write \(P(c,\lambda,t)\) for the section surface area divided by \(2\sigma_{n-3}\). For \(t>t_*+\xi\), with any fixed \(\xi>0\) and sufficiently small \(\lambda\) (uniformly in \(t\)), even the uppermost point of the uncut cylindrical section has \(z\le1/\sqrt{t}< z_0\); the section is independent of \(c\). The horizontal section is the unit ball in its hyperplane.

For \(0\le t<t_*\), use
\[
 V=\sqrt{1-th^2},\quad a=h t s,\quad g=\sqrt{a^2+V^2}=sG,\qquad
 G=\sqrt{1+(1-h^2)t}.
\]
At the corner of the unchamfered section \((x,v)=(h/s,V)\), its side outward normal in the meridian \((x,v)\)-plane is \((a,V)/g\), its cap outward normal is \((1,0)\). Put
\[
 D_h=\frac{g-a}{sV},\qquad
 R_h(c,t)=\frac{2}{c\{1+G/c+\sqrt{1+2ht/c+G^2/c^2}\}}.
\]
For a fixed \(t<t_*\), the derivative in \(\lambda\) at zero of the normalized section surface is
\[
 P_\lambda(c,0,t)= V^{n-3}D_h\,H(c,t),\qquad
 H(c,t)=e(c)\left[\frac{1-c R_h(c,t)}{\eta}-1\right].
 \tag{5}
\]
Here the cap height response per unit height in the meridian length is \(D_h\): increasing the end \(x=h/s\) by \(1/s\) adds side length \(g/(sV)\) and loses cap length \(a/(sV)\). Holding cap height fixed and chamfering by radial amount \(\delta\) removes cap- and side-legs \(\delta/V\) and \(\delta g/(cs V)\). The tangents of the removed legs at their old corner have inner product \(-a/g\), so the net length loss per \(\delta\) is
\[
 \frac{1+g/(cs)-\sqrt{\,1+2a/(cs)+g^2/(c^2s^2)\,}}{V}=D_h R_h(c,t),
\]
by rationalization. The new conic segment has its chord length to first order because its rescaled arc tends in \(C^1\) to that chord. The meridian formula for rotational surface area weights each piece by \(v^{n-3}\), uniformly \(V^{n-3}+O(\delta)\) along these short corner changes. Cap height shift in (2) is \(\lambda b+O(\lambda^2)\), bevel radius shift is \(\lambda d\). This gives (5), including \(t=0\) by direct meridian continuation.

The useful coefficient identity is exact. Temporarily remove the factor \(1+\theta(c-c_0)\) from \(e\), and call the corresponding function \(H^0\). At \(h=2,\ c=c_0\), the square root \(\sqrt{c^2+2cht+G^2}\) is \(5/4\) at every \(t\). Differentiating before setting \(c=c_0\) gives
\[
 \frac{H^0(c_0,t)}{e(c_0)}=\frac{G-1}{G+2},\qquad
 \frac{\partial_c H^0(c_0,t)}{e(c_0)}
  =\frac{8(G-1)^2+72t}{15(G+2)^2}.
 \tag{6}
\]
For example \((\log\sqrt{\eta/c})'=-16/15\) there, \((1/\eta)'=8/5\), and \(\partial_c(c+G+\sqrt{c^2+2cht+G^2})=(8+8t)/5\). Restoring the factor adds \(\theta(G-1)/(G+2)\) to the second quotient in (6). Since \(G\in[1/2,1]\), the positive term is at least \(8t/15\), whereas the loss is at most \(4\theta t/5\) using \(1-G=3t/(1+G)\). Also \(H(c,0)=0\) identically, and \(H\) is analytic in \((c,t)\) on a neighborhood of the compact strip with \(c=c_0,\ 0\le t\le t_*\), so \(\partial_c H(c,t)/t\) extends continuously at zero. On shrinking \(I\), \(\partial_c H(c,t)/t\) is uniformly positive for all \(0\le t\le t_*\).

Consequently \(P_c(c,\lambda,t)\ge0\) whenever \(0\le t\le t_*-\xi\) for fixed \(\xi>0\) and all sufficiently small \(\lambda>0\), uniformly in \(c\in I\). For the endpoint \(t=0\), here are the uniform Taylor details: \(P\) is jointly analytic in \((c,\lambda,t)\) across \(t=0,\lambda=0\) on this compact nongrazing range, by writing the meridian lengths as two \(x\)-graph integrals from \(0\) to \(z_0/s\) and from \(z_0/s\) to \(z_1/s\), plus the cap disk; the radii stay bounded away from zero and the conic graph's small signed integration interval provides the analytic extension. Both \(P_c(c,0,t)=0\) for all \(t\) and \(P_c(c,\lambda,0)=0\) for all small \(\lambda\) by (3). Thus \(P_c/(\lambda t)\) extends continuously to both zero sets with \(\lambda=0\) value \(V^{n-3}D_h\,H_c/t\), uniformly strictly positive on the stated compact set. This proves the assertion without losing a small oblique-angle range.

## 3. Uniform grazing comparison, including inactive caps

Choose \(t\) in a small fixed window about \(t_*=1/4\). For \(u=v^2\) let the lower and upper squared radii of the bevel be
\[
 u_0=1-tz_0^2,\qquad u_1=(1-\delta)^2-tz_1^2,\qquad u_1<u_0.
\]
If \(u_0\le0\), the section is uncut. Otherwise the nonflat meridian can be represented as \(x(v)=z(v)/s\), \(0\le v\le1\). The side graph is \(z_C(v)=\sqrt{(1-v^2)/t}\) and the bevel graph satisfies
\(\sqrt{tz_B(v)^2+v^2}+c z_B(v)=1+cz_0\). Then \(x\) is the cap constant for \(0\le u\le u_1^+\), the bevel graph for \(u_1^+\le u\le u_0\) and the side graph for \(u\ge u_0\), where \(u_1^+=\max(0,u_1)\). These switches follow directly by monotonicity of each upper bound on \(z\) as \(u\) increases, or by the single common points at \(z_0,z_1\). In particular if \(u_1\le0\) there is no cap arc. Both graphs used near \(u=0\) extend analytically in \(u,t,c,\lambda\), with \(z_B>0\); their \(x\)-derivatives with respect to \(v\) are
\[
 x_C'(v)=-\frac{v}{s\sqrt t\sqrt{1-v^2}},\qquad
 x_B'(v)=-\frac{v}{s(t z_B+c\sqrt{t z_B^2+v^2})}.
\]
Write \(\nu=(n-2)/2>0\). In the normalized meridian area \(\int v^{n-3}\sqrt{1+x'(v)^2}\,dv\) subtract the integrand of a flat cap. Call the resulting integrand in \(u\) \(f_C(u)\) or \(f_B(u)\). They have the expansions
\[
 f_C(u)=q_*u^\nu[1+O(|t-t_*|+u)],\qquad
 f_B(u)=q_*u^\nu[1-W(c)+O(|t-t_*|+|\lambda|+u)],
 \quad W(c)=1-(1+ch)^{-2},
 \tag{7}
\]
where \(q_*=1/(4s_*^2t_*)>0,\ s_*=(1+t_*)^{-1/2}\). The error for \(f_B/u^\nu\) holds with one \(c\)-derivative. Indeed the square-root excess starts with \(\tfrac12 x'(v)^2\), and replacing \(v^{n-3}dv\) by \(\tfrac12 u^{(n-4)/2}du\) proves (7); the ratio of the squared denominators at \(t_*,0,0\) is \((1+ch)^{-2}\).

The loss \(F=P_{\rm uncut}(t)-P\), when \(u_0>0\), is exactly
\[
 F=\int_0^{u_0}(f_C-f_B)\,du+\int_0^{u_1^+}f_B\,du .
\]
In this whole grazing window \(F\) is \(C^1\) in \(c\), also when a positive-part breakpoint is zero, since \(\nu>0\) and the integrands vanish at zero. Thus
\[
 F_c=(f_C-f_B)(u_0)u_0'+ f_B(u_1^+)u_1'
                  -\int_{u_1^+}^{u_0}\partial_c f_B\,du ,
 \tag{8}
\]
interpreting the second term as zero if \(u_1\le0\). Put \(A=e/h,\ B=d+b/h\), with primes below denoting \(c\)-derivatives. By (2),
\[
 \lambda^{-1}u_0'=2A'+O(|t-t_*|+\lambda),\quad
 \lambda^{-1}u_1'=-2B'+O(|t-t_*|+\lambda),\quad
 \lambda^{-1}(u_0-u_1)=2(A+B)+O(|t-t_*|+\lambda).
 \tag{9}
\]
All errors are uniform on \(I\). In particular, the integral in (8) is always on an interval of length \(O(\lambda)\), even when \(u_1<0\).

Set \(v_*=\sqrt{u_1^+/u_0}\in[0,1]\). Dividing (8) by \(2q_*\lambda u_0^\nu\), formulas (7)–(9) bound the result from above by
\[
 W A'-(1-W)B' v_*^{n-2}
 +\frac{2}{n} W'(A+B)\frac{1-v_*^n}{1-v_*^2}
 +O(|t-t_*|+\lambda+u_0).
 \tag{10}
\]
At \(v_*=1\) use the continuous limiting value of the ratio. For \(u_1\ge0\) this follows by integrating \(u^\nu\) exactly and using
\(u_0(1-v_*^2)=u_0-u_1\). For \(u_1<0\), the same upper bound uses \(v_*=0,\ u_0\le u_0-u_1,\ W'>0\). In estimating the error of the integral, use its \(O(\lambda)\) length and \(u^\nu\le u_0^\nu\); the bound is valid even if \(u_0\) is arbitrarily small compared to \(\lambda\).

The scalar main term in (10) is strictly negative, uniformly over \(v_*\in[0,1]\), on a sufficiently short \(I\). Verify it first at \(c_0\): for \(\theta=0\),
\[
 W=\frac{21}{25},\quad W'=\frac{32}{125},\quad
 A=\frac e2,\quad B=2e,\quad A'=-\frac8{15}e,\quad B'=\frac{28}{15}e.
\]
The chosen \(\theta\) adds \(\theta e/2\) to \(A'\) and \(2\theta e\) to \(B'\), with other displayed values unchanged. For \(n=3\), the expression is convex as a function of \(v_*\), since \((1-v^3)/(1-v^2)=v+(1+v)^{-1}\). Its endpoint values for \(\theta=0\) are \(-8e/375\) and \(-8e/75\); the chosen change adds at most \(21\theta e/50\). Both remain negative. For \(n\ge4\),
\[
 \frac{2}{n}\frac{1-v^n}{1-v^2}
 =\frac{1}{1-v^2}\int_{v^2}^1 y^{n/2-1}\,dy\le\frac{1+v^{n-2}}2
\]
by convexity and the trapezoid bound. Insert this into (10) and test the resulting affine function of \(v_*^{n-2}\) at 0 and 1: the value at 0 for \(\theta=0\) is \(-16e/125\) and at 1 is again \(-8e/75\); the tilt is again at most \(21\theta e/50\). Continuity and compactness in \(v_*\) give the asserted margin in \(I\).

Finally \(|u_0|\le O(|t-t_*|+\lambda)\) by (2), so choosing a sufficiently small fixed window \(|t-t_*|\le\xi\) and then sufficiently small \(\lambda\) makes (10) strictly negative whenever \(u_0>0\). Wherever \(u_0\le0\) the derivative is zero. Therefore \(P_c\ge0\) throughout the grazing window. Together with Section 2 this gives monotonicity in every direction, including both exactly vertical and exactly horizontal.

## 4. Strict gaps and smoothing

Choose distinct \(c_1<c_2\) in \(I\) and a single small \(\lambda>0\) as above. For \(K=C(c_1,\lambda)\), \(L=C(c_2,\lambda)\), equations (3)–(4) and the section comparison give \(S(K)>S(L)\) and \(S_H(K)\le S_H(L)\) for every \(H\). For convex bodies containing the origin in their interior the relative boundary of a central section is exactly its intersection with the ambient boundary. Dilate \(L\) about zero by a factor just above one so that the full surface comparison stays strict. All section measures are positive (uniformly bounded below by the presence of a common Euclidean inball), and scale with exponent \(n-2>0\), making their comparison strict with a uniform margin.

Approximate both bodies in support function uniformly by origin-symmetric smooth bodies of revolution with strictly positive curvature. One construction is averaging the support over rotations with a smooth central approximate identity on \(SO(n)\), then adding a small constant support (a small Euclidean ball), ensuring that the radius matrix is positive definite while preserving the rotational and central symmetries. The common inball converts sufficiently small Hausdorff error to multiplicative containment about zero, simultaneously in all central sections. Euclidean convex surface area is inclusion-monotone by the Cauchy projection formula in the relevant dimension and homogeneous, so the uniform section gaps and the strict full surface gap persist. This proves the theorem.
