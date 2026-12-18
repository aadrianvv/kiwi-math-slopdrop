# Relative isoperimetry near the ball at every fixed volume fraction

Research manuscript. Independently checked internally; not externally refereed. Companion to [the local hyperplane-bisection theorem](morgan-local-convex-body-hyperplane-bisection.md).

## 1. Statement and prior

Fix \(d\ge3\) and a volume fraction \(p\in(0,1)\). There are \(c_{d,p},\delta_{d,p}>0\) such that for every convex body \(K\) of the unit ball's volume, with centroid 0 and Hausdorff distance to the unit ball \(B\) below \(\delta_{d,p}\),
\[
 I_K(p|B|)\le I_B(p|B|)-c_{d,p}\|r_K-1\|_{L^2(S^{d-1})}^2. \tag{1}
\]
Here \(I_K\) is minimal relative perimeter in \(\operatorname{int}K\); spherical \(L^2\) uses Haar probability. For \(p\ne1/2\) the competitor can be taken to be a ball intersected with \(K\), or its complement; at \(p=1/2\) the companion theorem gives a hyperplane. Neighborhoods may depend on \(p\); this is not a uniform-in-\(p\) neighborhood or a global theorem.

This is a local answer, at every fixed fraction, to the conjecture formulated in [Morgan's 2010 note](https://sites.williams.edu/Morgan/2010/07/03/convex-body-isoperimetric-conjecture/), which asks for all convex \(K\) of equal volume. In the plane [Wang–Wang, Theorem 14](https://arxiv.org/pdf/2104.04954) prove a smooth perturbative comparison and [Chambers, 2026-12-16](https://doi.org/10.5281/zenodo.25296763) reports the full planar comparison; neither is the \(d\ge3\) result here. [Ros, Theorem 1.5](https://www.claymath.org/wp-content/uploads/2022/03/cmip02.pdf#page=188) supplies the classical identification of the ball's isoperimetric interfaces as the orthogonal spherical caps and the central disk (Burago–Maz'ya; Bokowski–Sperner; Almgren). Searches for the higher-dimensional comparison in a near-ball neighborhood did not locate this result.

## 2. Spherical competitor and averaged shape expansion

By complements take \(0<p<1/2\). Set \(q=d-1\). For the ball's cap let \(u\) be its axis, \(c=1/\tau>1\) the distance of the competing ball's center from 0, \(R=\sqrt{c^2-1}\) its radius, and \(w=R/c=\sqrt{1-\tau^2}\). Define \(A\) as the cap interface area, \(Q=|S^{d-2}|w^{d-2}\) as its boundary area, and \(\mu\) as the mean of \(-n\cdot u\) on the interface, where \(n=(x-cu)/R\). Thus
\[
 \mu=\frac{\tau^{q}}{q\int_w^1(1-t^2)^{(q-2)/2}dt},\qquad
 \Delta=\mu-w>0,\qquad q\mu A=wQ .
\]
Put \(k=q/R\). We use a competing ball with center \((c+a(u))u\) and radius \(R+b(u)\), where \(a\) is a finite-spherical-harmonic linear function of \(f=r_K-1\), to be chosen in §3, and \(b\) is adjusted to cut exactly \(p|B|\). Write \(A_K(c',R';u)\), \(V_K(c',R';u)\) for the corresponding interface area and inside volume. In this section all constants may depend on \(d,p\) and the fixed finite-dimensional operator giving \(a\). Use \(F=\|f\|_2\) and \(\eta=\|f\|_\infty+\|\nabla f\|_\infty\). For now work with smooth strictly convex \(K\); as in the half-volume companion, \(\eta=O(\sqrt{d_H(K,B)})\) by the radial normal angle.

Let \(H=H_\tau\) and \(D=D_\tau\) be the unnormalized spherical cap and latitude transforms,
\[
 Hf(u)=\int_{\omega\cdot u\ge\tau}f(\omega)\,d\sigma(\omega),\qquad
 Df(u)= (1-\tau^2)^{(d-3)/2}\int_{\nu\perp u} f(\tau u+w\nu)\,d\sigma(\nu),
\]
with \(D'=\partial_\tau D_\tau\). All spheres and equators under \(d\sigma\) have their area measures, and all brackets below denote averaging over \(u\). Define
\[
 \mathcal F=wD-kH,\qquad \mathcal T=(\tau-kw)D-w^2D',\qquad h=-Hf/A,\qquad
 S_0=Q\Delta(1/w-\mu)>0 .
\]
If \(Y(u)=A_K(c+a(u),R+b(u);u)\), the key estimates are
\[
\begin{split}
 \langle Y-A\rangle={}&-\tfrac12QF^2
 +\langle(h+\Delta a)\mathcal Tf\rangle\\
 &+\tfrac12\langle(-qA/R^2-Q)h^2-2Q\Delta ha+S_0 a^2\rangle +O(\eta F^2), \tag{2}\\
 \|Y-A-\mathcal Ff\|_1 &\ \lesssim \eta F. \tag{3}
\end{split}
\]
We justify the uniform small error, including nonsmooth-limit applicability.

**Radius and its bounds.** Uniformly near the base \(c,R\), the derivative \(V_{K,R'}=A_K\) is positive and bounded away from zero. Indeed the intersection boundary on the sphere \(x=c'u+R'n\) is a graph \(n\cdot u=U_K(u,c',R',\nu)\) over the corresponding latitude, with interior the smaller values of \(n\cdot u\). The base formula is \(U_B=(1-c'^2-R'^2)/(2c'R')\). The defining equation \(|x|-1-f(x/|x|)=0\) has derivative in \(n\cdot u\) bounded positively in the contact band. The two enclosing balls exclude other intersections, and \(U_K-U_B=O_{C^1}(\eta)\) in local moving frames, by implicit differentiation using only the first derivatives of \(f\). The cap area and the area vector \(\int n\,d\mathcal H^{d-1}\) on the clipped sphere therefore differ in \(C^1\) from the unit-ball values by \(O(\eta)\). The first derivatives of \(V_K\) in \(R',c',u\) are respectively area and the integrals of \(n\cdot u,\ c'n\cdot v\) for a unit tangent variation \(v\) of \(u\). They follow by differentiating the moving ball indicator, transversely at its contact with \(K\). Thus \(V_K-V_B=O_{C^2}(\eta)\) in these parameters. The exact volume equation has a unique nearby \(b(u)\), with
\[
 \|b\|_\infty\lesssim F,\qquad
 \|b\|_{C^2}\lesssim\eta,\qquad
 \|\nabla b\|_2\lesssim F. \tag{4}
\]
The first bound uses \(|K\triangle B|\lesssim F\) and \(\|a\|_{C^2}\lesssim F\); the second follows by twice differentiating the volume equation, since \(V_B\) is independent of \(u\). For the \(L^2\) derivative bound, the contact graph difference at a given \(\nu\) is bounded by \(C|f(\omega_B)|\) by the transverse equation, where \(\omega_B\) is the direction of the unperturbed unit-sphere contact point for these \(c',R'\). This direction differs by \(O(|a|+|b|)\) from \(\tau u+w\nu\). The tangent components of the clipped sphere's area vector are zero for \(B\); hence \(|\nabla_u V_K|\lesssim\int_{\nu\perp u}|f(\tau u+w\nu)|d\sigma+\eta F\). Integrate in squared norm by Jensen and rotation invariance of the fixed-latitude averaging, then differentiate the volume identity. This proves (4).

Writing \(P_*=|a|+|b|\) and \(s=|x|\), the spherical ball indicator is \(\omega\cdot u\ge T(s;c',R')\) with
\[
 T(s;c',R')=\frac{s^2+c'^2-R'^2}{2c's}.
\]
At the base \(T(1)=\tau,\ T_s(1)=0,\ T_c(1)=w^2,\ T_R(1)=-w\). Let \(\psi=b-wa\). The shell formula for \(V_K-V_B\) gives
\[
  b-\mu a=h+e,\qquad \|e\|_1\lesssim F^2,\quad \|e\|_\infty\lesssim F . \tag{5}
\]
To check the \(L^1\) remainder, the shell's linear term in \(f\) is \(Hf\). The difference of angular indicators can occur only when \(|\omega\cdot u-\tau|\lesssim P_*+|f(\omega)|^2\). In angular coordinates \(t=\omega\cdot u\), \(\nu\perp u\), small radial Lipschitz norm bounds this width by \(C(P_*+|f(\tau u+w\nu)|^2)\) and bounds \(|f(\omega)|\) there by \(C(|f(\tau u+w\nu)|+\eta P_*)\). The error from the strip after averaging is \(O(F^2)\), by \(P_*\lesssim F\) and latitude averaging; the shell radial weight error is also \(O(F^2)\). The unit-ball volume expansion is \(V_B(c+a,R+b)=p|B|+A(b-\mu a)+O(F^2)\). This proves (5).

**Averaging the signed shell.** We include details to avoid a bound involving second derivatives of \(f\). In both \(V_K-V_B\) and \(A_K-A_B\), interchange integration in \(u\) with radial integration from \(1\) to \(1+f(\omega)\) with signed radial factor \(s^{d-1}\). The sphere's area indicator is represented by
\[
 \delta_0(|s\omega-c'u|-R')=\frac{R'}{c's}\,\delta_0(\omega\cdot u-T(s;c',R')) .
\]
This can be implemented with smooth approximate identities and Fubini: in the original integrals the two surfaces intersect transversely, and in the following reversed integrals the roots are uniformly simple. Write now \(u=t\omega+\sqrt{1-t^2}\nu\), \(\nu\perp\omega\), and \(j(t)=(1-t^2)^{(d-3)/2}\). In the shell there is a unique root \(t_*(s,\omega,\nu)\) of \(t=T(s;c+a(u),R+b(u))\), within \(O(F+|s-1|^2)\) of \(\tau\). Outside that contact band the equation has definite sign, and inside it the derivative \(1-\partial_t T\) is positive by (4). The area kernel after the interchange is \(j(t_*)\,R'/(c's(1-\partial_tT))\) integrated over \(\nu\); the volume kernel is \(\int_{t_*}^1j(t)dt\) integrated over \(\nu\).

For clarity, let \(T_0(s)=T(s;c,R)\), and in the next formulas evaluate \(\psi,\partial_t\psi\) at \(u=\tau\omega+w\nu\). The first-order changes in the volume and the area kernels relative to the fixed base parameters, before the \(\nu\) integration, are
\[
 wj(\tau)\psi,\qquad
 \frac1s\left(\tau j(\tau)\psi-w^2[j'(\tau)\psi+j(\tau)\partial_t\psi]\right) . \tag{6}
\]
Indeed \(T(s;c',R')=T_0(s)-w\psi+O(F^2+F|s-1|)\) at a fixed \(u\); the derivative in \(t\) similarly replaces by \(-w\partial_t\psi\) at cost \(O((F+|s-1|)(|\nabla a|+|\nabla b|))\). Moving from the root to \(u=\tau\omega+w\nu\) costs at most \(C\eta(F+|s-1|^2)\) both for parameter values and first derivatives, by the \(C^2\) bound in (4). Also \(R'/c'=w+\tau\psi+O(F^2)\). Taylor expansion of \(j\) and of \(1/(1-\partial_t T)\) now gives the two displayed terms, plus a pointwise error bounded by
\[
 C\eta\big(F+|s-1|^2+(|\nabla a|+|\nabla b|)(\tau\omega+w\nu)\big).
\]
For the reciprocal's quadratic error use \(|\partial_tT|\lesssim\eta\). Its integrated contribution is \(O(\eta F^2)\) by (4), Cauchy–Schwarz and the \(L^2\)-bounded latitude averaging. Replacing the factors \(s^{d-1}\) or \(s^{d-2}\) in the first-order changes by 1 has the same error bound. The latitude measure is symmetric in \(u,\omega\); this follows from rotation invariance, and its differentiated identity gives the adjoint formula for the \(j'\psi+j\partial_t\psi\) term. Thus (6) contributes \(w\langle\psi Df\rangle\) to the mean volume change and \(\langle\psi(\tau D-w^2D')f\rangle\) to the mean area change.

At fixed base parameters the averaged area shell has constant radial factor \(s^{d-2} w|S^{d-2}|j(T_0(s))\), of value \(Q\) and derivative \((d-2)Q\) at 1 because \(T_0'(1)=0\). Thus it contributes \(Q\langle f+(d-2)f^2/2\rangle=-Q F^2/2+O(\eta F^2)\) by volume normalization. The base averaged volume shell similarly has factor \(s^{d-1}|S^{d-2}|\int_{T_0(s)}^1j\); its first two radial terms cancel to \(O(\eta F^2)\) by the same normalization. In the volume-subtracted area \(L=A_K-k(V_K-p|B|)\), these calculations give the first two terms of (2), initially with \(b-wa\) in place of \(h+\Delta a\).

To finish (2), in the unit-ball terms \(L_B=A_B-k(V_B-p|B|)\), first derivatives at \(c,R\) vanish and
\[
 (L_B)_{RR}=-qA/R^2-Q,\quad (L_B)_{Rc}=Q/w,\quad (L_B)_{cc}=-Q .
\]
These identities follow by differentiating \(A_B(c',R')=(R')^q|S^{d-2}|\int_{-1}^{U_B}j\), \(V_{B,R'}=A_B\), and \(V_{B,c'}=(R')^q|S^{d-2}|\int_{-1}^{U_B}t j(t)dt\). At the base \(U_R=0,\ U_c=-1/(c^2R),\ U_{RR}=-1/(cR),\ U_{Rc}=1/R^2,\ U_{cc}=(1-R^2)/(Rc^3)\). In the new variables \(b-\mu a,a\), the cross entry is \(-Q\Delta\) and the last diagonal entry \(S_0\), using \(q\mu A=wQ\). The Taylor remainder is \(O(F^3)\). In these quadratic terms and the mixed shell term use (5) to replace \(b-\mu a\) by \(h\); this costs \(O(\eta F^2)\) since \(\|\mathcal Tf\|_\infty\lesssim\eta\). This proves (2).

The simpler first-order bound (3) follows in the original radial shell at each \(u\). At fixed \(\nu\perp u\) there, the upper radial endpoint differs from 1 by \(g=f(T(1+g)u+\sqrt{1-T(1+g)^2}\nu)\), uniquely by transversality \(T_s=O(\eta)\). Hence \(g=f(\tau u+w\nu)+O(\eta(F+|g|^2))\) and, by absorbing the small quadratic term, \(|g|\le 2|f(\tau u+w\nu)|+C\eta F\). The area shell is \(wDf\) up to an absolute, averaged error \(O(\eta F)\). Here the smooth radial factor is \(s^{d-2}(R'/c')j(T(s))\); its error over the shell is bounded by \(C(F+|g|)|g|\) before \(\nu\) integration. The volume shell is \(Hf+O_{L^1}(F^2)\) as in (5), and the unit-ball Lagrangian has vanishing linear term. All remainders in (2)–(3) are uniform for small radial Lipschitz norm, independent of higher derivatives.

## 3. Resonances, axial optimization, and the sign

Write \(P_l\) for the zonal polynomial in ambient dimension \(d\), \(P_l(1)=1\), and \(\lambda=l(l+d-2)\). For \(l\ge1\) the multipliers satisfy
\[
 D_l=|S^{d-2}|j(\tau)P_l(\tau),\qquad
 H_l=|S^{d-2}|j(\tau)\,w^2 P_l'(\tau)/\lambda,\qquad
 \mathcal T_l=-\lambda H_l-\tau D_l .
\]
Indeed the second formula is integration of the zonal ODE in divergence form, and substituting \(D_l'\) gives the third. The first variation multiplier is
\[
 \mathcal F_l=w|S^{d-2}|j(\tau)
    [P_l(\tau)-q\tau P_l'(\tau)/\lambda]
   =-w^3|S^{d-2}|j(\tau) P_l''(\tau)/\lambda.
\]
Call \(l\ge2\) resonant if \(P_l''(\tau)=0\). First set \(a=0\) in the quadratic of (2). Its coefficient on each degree tends to \(-Q/2\) as \(l\to\infty\). To see this without a uniform asymptotic theorem, use \(P_l(t)=\mathbb E(t+i\sqrt{1-t^2}\,X)^l\), where \(X\) is a coordinate of a uniform \(S^{d-2}\) point (this is the rotation average of the harmonic power of a complex null linear form). At fixed interior \(t\), the modulus is strictly less than 1 almost surely for \(d\ge3\). Dominated convergence gives \(P_l(t)\to0\), \(P_l'(t)/l\to0\), and hence \(\lambda H_l^2,D_lH_l\to0\). Choose a finite degree cutoff after which the coefficients at \(a=0\) are at most \(-Q/4\).

Let \(\mathcal R\) be the resonant degrees \(l\ge2\) below that cutoff and take \(a=-(\Delta/S_0)\Pi_{\mathcal R}(\mathcal Tf+(Q/A)Hf)\). This is the promised finite-degree operator. Orthogonality of different degrees means that this optimizes the quadratic exactly on \(\mathcal R\), and does not change other coefficients. For a resonant degree put \(B_0=q/R^2,\ a_0=Q/A,\ y=\lambda+B_0-a_0\); the resonance identity is \(\tau D_l=B_0 H_l\). Its optimized coefficient is therefore
\[
 -\frac Q2+\frac{H_l^2}{2A}\left[2y-(B_0-a_0)-\frac{A\Delta^2}{S_0}y^2\right].
\]
Maximizing the bracket over \(y\in\mathbb R\) bounds it by
\(\frac{S_0}{A\Delta^2}-(B_0-a_0)=q\tau^2/(w\Delta)\). Since \(H_l/A=\mu P_l(\tau)/\tau\) on resonance, the coefficient is at most
\[
 \frac Q2\left[-1+\frac{\mu P_l(\tau)^2}{\Delta}\right]. \tag{7}
\]

There is a dimension-only bound on the resonant factor. The derivative \(qP_l'/\lambda\) is the normalized zonal \(\widetilde P\) of degree \(l-1\) in ambient dimension \(d+2\). Resonance gives \(P_l(\tau)=\tau\widetilde P(\tau)\) and \(\widetilde P'(\tau)=0\). For any normalized zonal \(P\) of degree at least two in ambient dimension \(D_0\), with \(M=D_0-1\) and spherical eigenvalue \(\Lambda\), every interior critical point \(t\) satisfies
\[
 |P(t)|^2\le
 \left(1+\frac{\Lambda(M-1)(M+2)}{2(\Lambda-M)}\right)^{-1}
 <\frac2{M(M+1)}. \tag{8}
\]
Here is an elementary proof. The normalized evaluation vectors in the spherical harmonic Hilbert space give unit vectors \(e(x)\) with \(\langle e(x),e(y)\rangle=P(x\cdot y)\). On a unit-speed great circle \(y(s)\) through \(y\) toward \(x\), the orthogonal vector \(z=e''(y(s))|_{s=0}+(\Lambda/M)e(y)\) has squared norm
\[
 P'(1)+3P''(1)-P'(1)^2=\frac{2\Lambda(M-1)(\Lambda-M)}{M^2(M+2)}.
\]
The norm identity differentiates \(P(\cos(s-s'))\) twice in each variable and uses the zonal ODE at 1, and its derivative there. At \(x\cdot y=t\) with \(P'(t)=0\), the same ODE gives \(\langle e(x),z\rangle=-\Lambda(1-1/M)P(t)\). Bessel's inequality for \(e(y),z/|z|\) proves (8). Degree one has no interior critical point, so it never occurs in this argument.

The cap mean satisfies \(\Delta\ge 2(1-w)/(d+1)\): after writing \(t=w+(1-w)x\) in its density, \((1-x)^{(d-3)/2}\) is tilted by the increasing factor \((1+w+(1-w)x)^{(d-3)/2}\). The mean of \(x\) cannot decrease (the covariance of increasing functions is nonnegative) and the original beta mean is \(2/(d+1)\). Hence \(\Delta/(\mu\tau^2)\ge1/(d+1)\). With \(M=d+1\), (8) gives \(\mu P_l(\tau)^2/\Delta<2/(d+2)<1\). In particular the coefficients in (7) have a fixed negative margin.

We now turn the averaged quadratic into the minimum comparison, despite possible positive coefficients on finitely many nonresonant degrees. If \(Y(u)\ge A-c_*F^2\) for all \(u\), (3) implies that the negative part of \(\mathcal Ff\) has \(L^1\) norm \(O(\eta F)+c_* F^2\). Its mean is \(O(F^2)\) by volume normalization, so \(\|\mathcal Ff\|_1=O(\eta F)\) for bounded \(c_*\). Every fixed nonresonant degree below the cutoff consequently satisfies \(\|f_l\|_2=O_l(\eta F)\): its nonzero multiplier is fixed and finite-dimensional projection is bounded from \(L^1\) to \(L^2\). The degrees 0 and 1 are \(O(F^2)\) in \(L^2\) by volume and centroid normalization. All remaining components have a fixed strictly negative quadratic coefficient by the cutoff and (7). Thus (2) gives \(\langle Y-A\rangle\le -c_0 F^2+O(\eta F^2)\) with \(c_0>0\) depending only on \(d,p\). For \(c_*<c_0/2\) and sufficiently small \(\eta\), this contradicts the proposed pointwise lower bound unless \(F=0\). The resulting competitor proves (1) for smooth bodies.

As in the half-volume proof, smooth positive-curvature approximation, recentering and volume normalization preserve the required small Hausdorff neighborhood and give uniform radial convergence. The finite-degree center correction passes to the limit uniformly and the cap volume equation's unique nearby radius converges by continuity and the lower derivative bound (or by the uniform two-ball contact comparison). One may take a convergent subsequence of the minimizing axes; convergence of the clipped regions in volume and lower semicontinuity of relative perimeter in the interior of the limiting \(K\) transfers the bound. Equivalently the uniformly transverse contact graphs converge uniformly, so the areas of the clipped spheres themselves converge. No smoothness of \(K\) or knowledge of its actual minimizers is used.
