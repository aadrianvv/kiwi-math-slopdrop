# Anisotropic infinite Dirichlet eigenpairs for every p>1: an alternative proof

Research proof, 18 December 2026. Independently checked within the project; not externally refereed.

**Relationship to the project.** The same anisotropic theorem already appears in the project's [p≥2](mazya-anisotropic-large-p-laplace.md) and [1<p<2](mazya-anisotropic-large-p-laplace-singular-range.md) manuscripts. This is an independent proof route, not a second result. The direct quotient barrier in §2 and the torsion barriers and unregularized Bernstein estimate in §4 give alternate arguments. The interior-only obstruction is also covered by [the earlier counterexample note](mazya-p48-literal-boundary-coefficient-obstruction.md).

**Theorem.** Let \(\Omega\subset \mathbb R^n\) be bounded, connected, and \(C^4\), \(n\ge2\), and \(1<p<\infty\). Suppose \(Q(x,\xi)\) is positively homogeneous of degree \(p\) in \(\xi\), \(C^2\) on \(\overline\Omega\times(\mathbb R^n\setminus\{0\})\), and positive on \(\overline\Omega\times S^{n-1}\). No convexity, evenness, or isotropy is required. Then
\[
 \Delta_p u+Q(x,Du)+\lambda=0,\qquad u(x)\longrightarrow-\infty\quad(d(x,\partial\Omega)\longrightarrow0)
\]
has a unique real \(\lambda\), which is positive, and the locally bounded weak solution is unique modulo constants. In the collar where \(d=d(x,\partial\Omega)\) is smooth set \(a(x)=(p-1)/Q(x,Dd(x))\). Every solution also satisfies, uniformly toward the boundary,
\[
             u=a(x)\log d+O(1),\qquad
             d\,Du=a(x)Dd+o(1).
\]
This settles the regular, uniformly positive anisotropic form of [Maz'ya's 2018 Problem 48, p.26](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=26). The printed positivity is only on \(\Omega\), and it does not explicitly require uniform growth bounds at the boundary. Section 6 gives a distinct counterexample under that literal broader reading. It does not apply when \(Q\) is bounded on the closed unit-gradient bundle.

Write \(w=-u\), \(H(x,\xi)=Q(x,-\xi)\) and \(P_\lambda(w)=-\Delta_pw+H(x,Dw)+\lambda\). Thus the equation is \(P_\lambda(w)=0\), with \(w\to+\infty\), and \(b|\xi|^p\le H(x,\xi)\le B|\xi|^p\) for \(0<b\le B\). We use classical interior \(C^{1,\alpha}\) estimates for locally bounded weak solutions with \(p\)-natural growth right-hand side (DiBenedetto, [Nonlinear Anal. 7 (1983), 827–850](https://doi.org/10.1016/0362-546X(83)90061-5); Tolksdorf, [JDE 51 (1984), 126–150](https://doi.org/10.1016/0022-0396(84)90105-0), \(1<p<\infty\)). Locally bounded families with the same natural growth constants are \(C^1_{\rm loc}\)-precompact. On every open set where the gradient is nonzero the smooth equation is uniformly elliptic locally and Schauder bootstrapping gives classical solutions (and three derivatives for the differentiated equation below). In particular comparisons with smooth touching tests of nonzero gradient can always be made classically there.

## 1. Collar barriers and fixed-domain comparison

Fix \(0<\theta<1\). For \(\sigma=\pm1\) and \(s=d\pm\delta>0\) use
\[
                    W_\sigma=-a(x)\log s+\sigma s^\theta .
\]
The plus perturbation is a strict subsolution and the minus perturbation a strict supersolution in a sufficiently small collar, uniformly for all shifts \(0<\delta<\rho/2\). Here and throughout the minus shift is used only on \(d>\delta\). To check this, write \(n_x=Dd\) and \(y=a-\sigma\theta s^\theta\). Then \(DW_\sigma=-y n_x/s+O(|\log s|)\), and
\[
 D^2W_\sigma=[a+\sigma\theta(\theta-1)s^\theta]n_x\otimes n_x/s^2
                 +O(s^{-1}(1+|\log s|)).
\]
All constants are uniform since \(a=(p-1)/H(x,-n_x)\) is positive \(C^2\) in the collar. In particular its defining value is at the actual \(x\), not its projection, so no error of order \(\delta\) survives when \(s\downarrow0\). Divide \(P_\lambda W_\sigma\) by \((p-1)y^{p-2}s^{-p}\), using
\(\Delta_pV=|DV|^{p-2}(\operatorname{tr}D^2V+(p-2)\widehat{DV}^{\,T}D^2V\,\widehat{DV})\). The result is
\[
 -a-\sigma\theta(\theta-1)s^\theta+y^2/a+O(s(1+|\log s|))
   =-\sigma\theta(1+\theta)s^\theta+o(s^\theta).
\]
A fixed \(\lambda\) contributes only \(O(s^p)\). On \(d=\rho\) add suitable bounded constants, independent of the small shift, to bracket a given large solution. The lower barrier with \(s=d+\delta\) is finite at \(d=0\), while the upper barrier with \(s=d-\delta\) is infinite at \(d=\delta\). If a comparison failed, moving the barrier by the extremal difference would give an interior touching test of nonzero gradient and of the wrong strict sign. Sending \(\delta\downarrow0\) proves \(w=-a(x)\log d+O(1)\).

We will use weak comparison on smooth compactly contained subdomains. For \(p>2\) the precise results needed are [Leonori–Porretta, CPDE 41 (2016), Thm.4.1(ii),(iii)](https://iris.uniroma1.it/retrieve/e383532a-0e4b-15e8-e053-a505fe0a3de9/Leonori_Large_2016.pdf#page=18): for \(H+\lambda\) with \(\lambda>0\), their (4.6) with \(\tau=-1\) follows from
\[
  -(H_\xi\cdot\xi-(p-1)(H+\lambda))=(p-1)\lambda-H \ \ge\ (p-1)\lambda-B|\xi|^p.
\]
The other hypothesis is \(|H_\xi|\le C(1+|\xi|^{p-1})\), and strict comparison also follows from their (iii). For \(1<p\le2\) there is a direct bounded-gradient proof. For ordered boundary traces of sub/supersolutions \(z_1,z_2\) to the same equation, let \(\phi_k=(z_1-z_2-k)_+\) for \(k\ge0\), and \(E_k=\{\phi_k>0,D(z_1-z_2)\ne0\}\). Strong monotonicity on the bounded gradient range and the Lipschitz bound on \(H\) give
\[
 c\|D\phi_k\|_2^2\le C\|D\phi_k\|_2\|\phi_k\mathbf1_{E_k}\|_2
     \le C'|E_k|^\gamma\|D\phi_k\|_2^2,
\]
for some \(\gamma>0\) by Sobolev on the zero extension (in \(n=2\) take any fixed finite exponent above two). These tests are Lipschitz there or can be Sobolev-approximated. If the supremum \(M>0\), take \(k\uparrow M\); \(|E_k|\to0\) because the gradient vanishes almost everywhere on a fixed level. This is a contradiction. The argument also permits the same nonnegative discount \(\mu z\) on both sides.

## 2. Half-space rigidity with anisotropy

Let \(H_0\) be a frozen Hamiltonian as above, let \(t=x_n>0\), and set \(a_0=(p-1)/H_0(-e_n)\). We claim that every weak solution of \(-\Delta_pw+H_0(Dw)=0\) in the half-space with \(|w+a_0\log t|\le C\) is \(-a_0\log t+\)constant.

Indeed \(f=e^{-w/a_0}\) satisfies
\[
 -\Delta_pf+F(Df)/f=0,\qquad F(\xi)=(p-1)|\xi|^p-a_0H_0(-\xi).
\]
The identity follows by the flux chain rule and is also valid weakly on compacts since \(f>0\). Write \(v=f/t\), so \(0<m=\inf v\le \sup v=M<\infty\). Work first with a smooth test \(\widetilde v\) touching \(v\) such that \(\xi=D(t\widetilde v)\) has \(\xi_n>0\). Since \(F(se_n)=0\) for \(s>0\), integrate the first derivatives of \(F\) along its tangential line to write \(F(\xi)=B'(\xi)\cdot \xi'\) with \(|B'(\xi)|\le C|\xi|^{p-1}\). Put \(A=I+(p-2)\widehat{\xi}\otimes\widehat{\xi}\); its ellipticity constants are \(\ell=\min(1,p-1),\ L=\max(1,p-1)\). At the contact point the equation applied to the test \(t\widetilde v\), divided by \(-t|\xi|^{p-2}\), is
\[
 {\cal L}\widetilde v=A:D^2\widetilde v+\frac{2A_{nn}}t\partial_t\widetilde v
                  +\frac{\beta'}t\cdot D'\widetilde v,\qquad
 \beta'_i=2A_{in}-\frac{B_i'(\xi)}{v|\xi|^{p-2}}.
\]
Consequently a test from below must have \({\cal L}\widetilde v\le0\), and one from above must have \({\cal L}\widetilde v\ge0\). We only use contact tests with \(\xi_n\ge m/2\) and \(|\xi|\le M+2\), so \(|\beta'|\le B_0\) uniformly. Two useful properties are \({\cal L}(1/t)=0\), and the following positive barrier.

Choose \(k\) so large that \(2\ell k-2 B_0\sqrt{1+k}>2(n-1)L\). In \(0<t\le1\) put \(g=1+kt-|x'|^2\), \(\psi=(g_+)^2\). Everywhere \(g>0\),
\[
 {\cal L}\psi\ge 2g[-2(n-1)L+(2\ell k-2B_0|x'|)/t]>0,
\]
by dropping the positive quadratic term from its Hessian; \(|x'|<\sqrt{1+k}\) there. Let the top disk be \(|x'|\le\sqrt{2+k}\), \(t=1\). If \(v\ge m+\gamma\) on this disk, compare with \(m+\eta\psi-\epsilon/t\); if \(v\le M-\gamma\), compare with \(M-\eta\psi+\epsilon/t\). Choose \(\eta>0\) so small that \(\eta\max\psi<\gamma\) and \(\eta(\psi+t|\psi_t|+t|D'\psi|)\le\min(m/4,1/2)\). The comparisons hold on the top and lateral boundary, and on a bottom \(t=\delta_\epsilon\) sufficiently small. At a failure slide the quotient barrier by a constant to touch from below or above. The contact has \(\psi>0\) and \(\epsilon/t<\eta\psi\), since \(m\le v\le M\). Its normal derivative as a test for \(f\) is \(v\pm\epsilon/t\pm\eta t\psi_t\), hence at least \(m/2\), and the full test gradient is bounded by \(M+2\). Thus the chosen \(B_0\) works independently of \(k\), and the strict signs of \({\cal L}(\pm\eta\psi)\) contradict the touching inequalities. There is no need to assign a differential operator at a zero gradient or at \(g=0\). Letting \(\epsilon\downarrow0\) propagates the top gap to \(v\ge m+(9/16)\eta\), respectively \(v\le M-(9/16)\eta\), on \(|x'|\le1/2,\ 0<t<1\).

If \(m<M\), choose any sequence \(R\to\infty\) and extract a locally \(C^1\) convergent subsequence of \(w(Rx)+a_0\log R\); uniform bounds on compacts follow from the bounded offset, and the scaled equation is unchanged by positive homogeneity. Its limiting quotient \(v_\infty\) is still between \(m\) and \(M\). A contact with either bound at an interior point forces equality with that bound identically: in the \(w\) variable the corresponding reference is \(-a_0\log t-a_0\log m\) or \(-a_0\log t-a_0\log M\), whose gradient never vanishes, so difference linearization and the classical strong maximum principle apply near every contact, making the contact set open and closed. Thus at least one of the two bounds has a strict uniform margin over the entire compact top disk for the limit and then for all sufficiently large scaled solutions on the chosen subsequence. Apply the propagation estimate with fixed \(\eta>0\) to these quotients \(v(Rx)\). It gives a fixed improvement of the corresponding global bound on \(|x'|\le R/2,\ 0<t<R\), a contradiction to the definition of \(m\) or \(M\). This proves the claim.

## 3. Boundary gradient for every large solution

If \(x_j\) approaches the boundary, put \(d_j=d(x_j)\), let \(y_j\) be the nearest boundary point, and take an orthogonal \(O_j\) with \(O_je_n=Dd(y_j)\). The functions
\[
          w(y_j+d_jO_j z)+a(y_j)\log d_j
\]
on the rescaled domains solve the equation with Hamiltonian \(H(y_j+d_jO_j z,O_j\xi)\) and constant \(d_j^p\lambda\). The domains exhaust the half-space locally. On its every compact set, \(d(y_j+d_jO_j z)/d_j\to z_n\) and \(a(y_j+d_jO_j z)-a(y_j)=O(d_j)\). By §1 and local \(C^1\) compactness, any limiting solution after passing also in \(y_j,O_j\) differs from \(-a_0\log z_n\) by a globally bounded amount (the same bound on every compact), with the required frozen \(a_0\). Section 2 gives its gradient at \(z=e_n\); the arbitrary sequence proves \(d\,Dw=-a(x)Dd+o(1)\) uniformly.

## 4. Existence at a positive eigenvalue

Let \(V\) be a positively rescaled \(p\)-torsion function, so \(-\Delta_p V=\kappa>0,\ V|_{\partial\Omega}=0,\ 0<V\le1/4\). The usual Dirichlet \(C^{1,\alpha}\) regularity and Hopf lemma give bounded gradient on the closure and \(|DV|\ge c>0\) in a collar. For \(0<\mu\le1\) solve the finite problem
\[
 -\Delta_p z+H(x,Dz)+\mu z=0,\qquad z|_{\partial\Omega}=K .
\]
Take \(A_-<(p-1)/B,\ A_+>(p-1)/b\), large \(K\), \(s=V+e^{-K/A_+}\le1/2\). Global ordered sub/supersolutions are
\[
                -A_-\log s-C/\mu,\qquad -A_+\log s+C/\mu .
\]
For \(-A\log s\) the sum \(-\Delta_p+H\) equals
\[
 A^{p-1}s^{-p}\big[A H(x,-DV)-(p-1)|DV|^p-\kappa s\big].
\]
This is a weak flux-chain calculation, including where \(DV=0\). On a small collar the leading \(s^{-p}\) term has the indicated sign and dominates the discount times the log. On its compact complement all nondiscounted terms are bounded uniformly in the shift, so choose \(C\) large. The boundary traces straddle \(K\), and the subsolution is at most \(K\) everywhere. The obstacle-free [Boccardo–Murat–Puel, Theorem 2 and following remark](https://link.springer.com/content/pdf/10.1007/BF01766148.pdf#page=11) applies after subtracting \(K\): leading field \(|\xi|^{p-2}\xi\) has their coercivity, growth, and strict monotonicity, \(a_0=0\), obstacle \(-\infty\), the translated subsolution is nonpositive, both barriers are \(W^{1,\infty}\), and the lower term \(H(x,\xi)+\mu(z+K)\) obeys their (5.2). It gives a bounded weak solution between these barriers for each \(K\). For fixed \(\mu\), let \(K\to\infty\) by the local \(C^1\) estimates. This gives \(z_\mu\to+\infty\) at the boundary and \(\mu z_\mu\) uniformly bounded on every interior compact, by the same barriers after removing the shift.

Here is the needed interior gradient estimate independent of \(\|z_\mu\|_\infty\) (the analogue of Leonori–Porretta Theorem 2.5, with a direct proof covering also \(p<2\)). Let \(r=|Dz_\mu|\), \(v=r^2/2\), \(P=I+(p-2)\widehat{Dz_\mu}\otimes\widehat{Dz_\mu}\) and \({\cal F}=r^{2-p}(H(x,Dz_\mu)+\mu z_\mu)\). On \(r>0\) the normalized equation is \(P:D^2 z_\mu={\cal F}\). Differentiating it gives
\[
 P:D^2v+\big((D_\xi P):D^2z_\mu-D_\xi{\cal F}\big)\cdot Dv
 =\operatorname{tr}(D^2z_\mu P D^2z_\mu)+D_x{\cal F}\cdot Dz_\mu+\mu r^{4-p},
\]
where \(D_x,D_\xi\) differentiate keeping the value variable fixed. When \(r\) is large (in terms of the local bound on \(|\mu z_\mu|\)), \({\cal F}\ge b r^2/2\), so \(|D^2 z_\mu|\gtrsim r^2\). Also \(|D_x{\cal F}\cdot Dz_\mu|\lesssim r^3\) by homogeneity and smoothness on the sphere. Thus the right side is \(\ge c(|D^2 z_\mu|^2+r^4)\), and the drift is bounded by \(C(|D^2 z_\mu|/r+r)\). At a positive maximum of \(\chi^2 v\) for a smooth compact cutoff \(\chi\), either \(r\) is bounded already or the equation is classical right there. The product rule and \(Dv=-2vD\chi/\chi\) give
\[
 c\chi^2(|D^2 z_\mu|^2+r^4)
              \le C r^2 + C\chi r|D^2 z_\mu|+C\chi r^3 .
\]
Young's inequality yields \(\chi r\le C'\). This proves compact-local uniform gradient bounds, without a regularized singular-gradient calculation.

Normalize \(w_\mu=z_\mu-z_\mu(x_0)\), \(c_\mu=\mu z_\mu(x_0)\). By connectedness and the local Lipschitz bounds, \(w_\mu\) is uniformly bounded on compacts, and a subsequence converges locally in \(C^1\) to \(w\) with \(P_\lambda(w)=0\), \(\lambda=\lim c_\mu\). To preserve blow-up, choose a fixed small collar and a constant \(A<(p-1)/B\). There \(-A\log(d+\delta)-C_1\) is a strict subsolution for \(-\Delta_p+H+\mu w_\mu+c_\mu\) interpreted as an operator with value term \(\mu\,(\cdot)+c_\mu\): its negative leading \(s^{-p}\) term dominates the log and bounded \(c_\mu\) uniformly. Choose \(C_1\ge0\) independent of \(\mu,\delta\) to meet the inner \(d=\rho\) slice, where \(w_\mu\) is uniformly bounded. The comparison is strict-touching as in §1, and the shift of a lower test downward also decreases its discount term. Let \(\delta\downarrow0\) and then \(\mu\downarrow0\). The common lower logarithm implies \(w\to+\infty\).

Finally any large solution has \(\lambda>0\). If \(\lambda\le0\), choose \(a_*\le(p-1)/B\) and set \(f=e^{-w/a_*}\). It is positive, tends uniformly to zero at the boundary, and
\[
 -\Delta_p f=\frac{a_*H(x,-Df)-(p-1)|Df|^p}{f}
                          +\frac{\lambda}{a_*^{p-1}}f^{p-1}\le0 .
\]
The weak maximum principle on compact superlevel domains, or the test \((f-\eta)_+\) for small \(\eta>0\), contradicts positivity.

## 5. Uniqueness, including the singular range

For a large solution at \(\lambda_1\) and \(0<k<1\),
\[
 P_{\lambda_2}(k w_1)=\lambda_2-k^{p-1}\lambda_1
                                    -(1-k)k^{p-1}H(x,Dw_1).
\]
If \(\lambda_1>\lambda_2\), take \(k^{p-1}\lambda_1>\lambda_2\). By §1, \(k w_1-w_2\to-\infty\), and the same holds for every finite constant translate. Comparing on interior truncations by §1 would give \(k w_1+C\le w_2\) for every \(C\), impossible.

For two solutions at the same positive \(\lambda\), §3 makes \(H(x,Dw_1)\to\infty\) uniformly. The last displayed formula is then strictly negative on a fixed small collar for all \(k<1\) sufficiently near one. Comparing on that collar after shifting by the maximum of \(k w_1-w_2\) at \(d=\rho\), then sending \(k\uparrow1\), bounds \(w_1-w_2\) there by its maximum on the slice. On the interior core §1 gives the same bound. Hence after one additive shift the functions are ordered on the whole domain and touch at an interior point of the slice. Both gradients there are nonzero by §3. For \(p>2\), the strong comparison principle [Leonori–Porretta, Thm.5.1](https://iris.uniroma1.it/retrieve/e383532a-0e4b-15e8-e053-a505fe0a3de9/Leonori_Large_2016.pdf#page=26), from Leonori–Porretta–Riey, gives equality everywhere: the added constant satisfies \((H+\lambda)(x,0)>0\) and \(|H_\xi(x,\xi)|=O(|\xi|^{p-1})=O(|\xi|^{(p-2)/2})\) for \(|\xi|\le1\). For \(p=2\) use classical strong comparison. For \(1<p<2\), classical local comparison at the contact (where the gradients are nonzero) first gives equality on an open set. The following argument propagates it across critical points.

Let \(h=w_2-w_1\ge0\) after the shift, and set \(r=|Dw_2|+|Dw_1|\). On \(r>0\) the \(p\)-flux difference has norm at most \(C r^{p-2}|Dh|\) and scalar product with \(Dh\) at least \(c r^{p-2}|Dh|^2\) (integrate the derivative along the gradient segment; the singularity exponent lies in \((-1,0)\)). Homogeneity gives \(|H(x,Dw_2)-H(x,Dw_1)|\le C r^{p-1}|Dh|\). Choose a smooth one-variable cutoff \(\chi(w_1)\) equal to one where \(w_1\le K\) and zero where \(w_1\ge K+1\); its support is compact because \(w_1\to+\infty\). For \(\varepsilon>0\) the test \(\chi(w_1)^2/(h+\varepsilon)\) is an admissible compactly supported Sobolev test, using approximation on that compact in the weak divergence equation. The two constants cancel. Young's inequality in the tested difference gives
\[
 \int_{\{r>0\}}\chi^2 r^{p-2}|D\log(h+\varepsilon)|^2
 \ \le C\int_{\{r>0\}}\big(r^{p-2}|D\chi|^2+\chi^2 r^p\big)\le C_K .
\]
All terms vanish by convention where \(r=0\); both \(Dh,D\chi\) vanish there. Even before Young's inequality the energy is finite for each \(\varepsilon\), since \(|Dh|\le r\), and \(|D\chi|\le C_K r\) makes the cost integrable even if \(r^{p-2}\) itself is not. On every interior compact the weight for \(r>0\) has a positive lower bound and \(K\) can be chosen so \(\chi=1\). Thus \(D\log(h+\varepsilon)\) is locally uniformly \(L^2\)-bounded. If \(h>0\) somewhere, connect a ball with \(h\ge c>0\) to a ball in the open contact set inside a bounded connected Lipschitz subdomain compact in \(\Omega\). Poincaré bounds the difference of the averages of \(\log(h+\varepsilon)\) on the two balls, contradicting \(\log\varepsilon\to-\infty\) on the contact ball. Hence \(h\equiv0\).

## 6. The separately scoped obstruction to unrestricted interior coefficients

For any \(p>1\), allow instead \(H(x,\xi)\ge b(d)|\xi|^p\) on a smooth collar, where \(b>0\) is continuous for \(d>0\). If
\[
                 \int_0^\rho\frac{dt}{\int_0^t b(s)\,ds}<\infty
                 \quad (1/\infty=0),
\]
there is no locally bounded large solution with \(\lambda\ge0\). Choose \(D>\|\Delta d\|_\infty/(p-1)\) and set
\[
 v_\delta(t)=\frac{(p-1)e^{Dt}}{\int_\delta^t e^{Ds}b(s)\,ds},\qquad
 \psi_\delta(d)=\int_d^\rho v_\delta(t)\,dt,\quad \delta<d\le\rho.
\]
Since \(v_\delta'=Dv_\delta-bv_\delta^2/(p-1)\), direct substitution yields \(P_\lambda(\psi_\delta)\ge[(p-1)D+\Delta d]v_\delta^{p-1}+\lambda>0\). The barrier tends to \(+\infty\) at \(d=\delta\) (locally \(v_\delta(t)\asymp (t-\delta)^{-1}\)); add \(\max_{d=\rho}w\) at the outer slice. It is a strict nonzero-gradient upper test, hence bounds \(w\) on \(\delta<d\le\rho\). At each fixed \(d>0\), monotone convergence as \(\delta\downarrow0\) gives a limit bounded uniformly in \(d\) by the stated finite integral times a fixed factor. This contradicts boundary blow-up. For example take \(b(t)=t^{-q}\) for any \(q>0\), and \(Q(x,\xi)=b(d)|\xi|^p\) near the boundary of a ball, extended smoothly positively in the interior (away from \(\xi=0\)). Such \(Q\) is permitted by positivity stated only in \(\Omega\), not by the theorem's bounded coefficient assumptions.

**Priority.** The Leonori–Porretta 2016 Theorems 2.15 and 2.17 already give the eigenpair for \(p>2\) under the asymptotically isotropic boundary hypothesis (2.22), including positively homogeneous Hamiltonians isotropic on the boundary. Their Remark 2.14 already covers existence of the discounted large solutions with mere two-sided power comparability; their proof of the ergodic limit and their strict-comparison route motivate the construction here. Their half-space analysis at \(q=p\) turns the frozen equation into an ordinary \(p\)-harmonic one using isotropy. The new steps here are the genuinely anisotropic bounded-offset half-space rigidity and its uniform normal gradient consequence, together with full eigenpair uniqueness in the singular range without assuming an integrable inverse-gradient weight. The bounded Dirichlet existence theory and a priori devices are credited above. Targeted searches did not locate these conclusions at this anisotropic scope; this is not exhaustive priority certification.
