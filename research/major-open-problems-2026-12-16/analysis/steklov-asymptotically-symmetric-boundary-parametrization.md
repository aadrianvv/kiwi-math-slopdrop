# Vanishing Steklov product deficit forces asymptotic symmetry of the conformal arclength parametrization

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Let \(\Omega\) be a bounded chord–arc Jordan domain (in particular, any bounded Lipschitz Jordan domain). Let \(L\) be its perimeter, and let \(\theta=p(s)\) be the angular coordinate of the inverse Riemann map on its positively oriented arclength boundary, as an increasing lift. For the positive Steklov eigenvalues \(\sigma_j\), put
\[
 \Delta_N=\sum_{j=1}^{2N}\log \frac{2\pi\lceil j/2\rceil}{L\sigma_j}.
\]
**Theorem.** If \(\Delta_N\to0\), then \(p\) is symmetric in the quasisymmetric-homeomorphism sense:
\[
 \lim_{\delta\downarrow0}\ \sup_s
 \left|\frac{p(s+\delta)-p(s)}{p(s)-p(s-\delta)}-1\right|=0. \tag{1}
\]
In fact every normalized local blow-up of \(p\) is the identity. Consequently failure of (1) obstructs Steklov-isospectrality to a smooth simply connected planar domain. This includes rough boundaries with no well-defined corner angle, not just piecewise smooth ones. This is a necessary condition, not a characterization of smoothness or sufficiency for smooth isospectrality.

This extends the [polygonal finite-product obstruction](steklov-spectrum-detects-polygonal-corners.md) in a different direction. The statement only needs failure of convergence to zero for a nonsymmetric \(p\); it does not assert the stronger positive liminf for arbitrary \(p\). The local transformations here come from arclength and the conformal angle of one side, not the interior–exterior conformal welding. The standard theory of boundary reparametrization used below is distinct from the spectral implication; compare [Nag–Sullivan, Theorem 3.1 and Proposition 4.1](https://ir.library.osaka-u.ac.jp/repo/ouka/all/8848/ojm32_01_01.pdf#page=11). [Karpukhin–Lagacé–Polterovich](https://link.springer.com/article/10.1007/s00205-023-01912-6) give the weighted variational equivalence and the one-term Weyl law, not this inverse regularity condition.

## 1. Vanishing deficit implies vanishing Fourier leakage

Normalize \(L=2\pi\), put \(q=p^{-1}\), and use mod-constant functions when working in homogeneous spaces. Both \(q,p\) are circle quasisymmetries: the chord–arc parametrization is bi-Lipschitz, the boundary is a quasicircle by the Ahlfors criterion, and its Riemann map extends quasiconformally. Their increasing periodic lifts are quasisymmetric on the line. This last fact follows directly by the adjacent interval comparison for small intervals, compactness for the remaining bounded lengths, and \(p(s+2\pi)=p(s)+2\pi\) for large lengths.

Equip \(\mathcal V=\dot H^{1/2}(ds)\) with the pullback Dirichlet norm via \(u(s)\mapsto u(q(\theta))\), equivalent to the usual norm by Nag–Sullivan. Let \(H=L^2_0(ds/(2\pi))\), let \(R:\mathcal V\to H\) choose the zero-mean representative, and let \(J\) be the arclength conjugate of the conformal Fourier multiplier \(\operatorname{sgn} k\). Quasisymmetric invariance of the derivative pairing, [Nag–Sullivan, Proposition 4.1](https://ir.library.osaka-u.ac.jp/repo/ouka/all/8848/ojm32_01_01.pdf#page=13), gives \(\langle Ju,v\rangle_{\mathcal V}=\langle -i\partial_s u,v\rangle\). The compact inverse Steklov operator is \(A=RR^*\): by [Karpukhin–Lagacé–Polterovich, Proposition 4.1 and Theorem 1.7](https://link.springer.com/article/10.1007/s00205-023-01912-6), the chord–arc conformal density is in \(L^r\) for some \(r>1\) and the weighted-disk variational problem is equivalent to the actual one. Also \(B=RJR^*\) is the inverse of the signed operator \(-i\partial_s\) on \(H\), by the derivative pairing and \(J^2=I\).

The polar isometry \(R=A^{1/2}U\) gives \(B=A^{1/2}S A^{1/2}\), \(S=UJU^*\). For \(E_N=\operatorname{span}\{e^{iks}:0<|k|\le N\}\), set \(F_N=A^{1/2}E_N\). Then
\[
 \prod_{j=1}^{2N}\lceil j/2\rceil^{-1}
 =|\det B_{E_N}|=\det(A_{E_N})\,|\det S_{F_N}|
 \le\left(\prod_{j=1}^{2N}\sigma_j^{-1}\right)|\det S_{F_N}|.
\]
The equality is Gram compression and the inequality is min–max. Thus \(\Delta_N\ge-\log|\det S_{F_N}|\ge0\). All singular values of the compression are at most one, so \(\Delta_N\to0\) implies its minimum singular value tends to one; the isometry \(S\) then has vanishing leakage from \(F_N\). Pulling back by \(U^*\), the corresponding subspace \(R^*E_N\) equals \(J\) times the class of \(E_N\) in \(\mathcal V\), since \(B e^{iks}=k^{-1}e^{iks}\). Let \(T=-iJ\) be the arclength conjugate of the circle Hilbert transform and \(\Pi_N\) the ordinary Fourier projection to \(|k|\le N\). Equivalence of the two energy norms and the best-approximation property of \(\Pi_N\) imply
\[
 \|(I-\Pi_N)T\Pi_N\|_{\dot H^{1/2}(ds)\to\dot H^{1/2}(ds)}\to0 . \tag{2}
\]
The smooth simply connected product limit is zero by the smooth ordered superpolynomial asymptotics and the Edward–Wu determinant formula, as in the polygonal manuscript. The perimeter is spectral for the chord–arc domain by [Karpukhin–Lagacé–Polterovich, Theorem 1.9 and Proposition 4.1](https://link.springer.com/article/10.1007/s00205-023-01912-6).

## 2. Rescaling turns (2) into exact preservation of every real frequency band

Take arbitrary \(s_j\) and \(\delta_j\downarrow0\), lift \(\theta_j=p(s_j)\), and put
\[
 \epsilon_j=p(s_j+\delta_j)-p(s_j)>0,\qquad
 g_j(x)=\frac{p(s_j+\delta_j x)-\theta_j}{\epsilon_j}.
\]
The \(g_j\) and their inverses are uniformly quasisymmetric on the real line and fix \(0,1,\infty\). By compactness, pass to a subsequence converging locally uniformly, along with inverses, to a normalized quasisymmetry \(g\). Here one can use just interval subdivision: adjacent equal intervals have comparable image lengths; halving a nested interval reduces its image by a factor bounded away from one, and doubling outwards increases the image by a fixed factor \(>1\). Accordingly normalized maps and inverses have two-sided power growth at infinity, and on each bounded interval have uniform positive Hölder exponent. More explicitly, further restricting to intervals of length at most one centered at \(w\), one gets
\[
 |g_j^{-1}(w+u)-g_j^{-1}(w)|\le C(1+|w|)^B |u|^\eta,\qquad |u|\le1,\tag{3}
\]
for fixed \(B,\eta>0\): Dyadically subdivide a unit interval starting at \(w\), with its total image bounded by the global power estimate. The lower power growth and the same estimates for \(g_j\) give equicontinuity of both families and prevent a finite endpoint or interval collapse in the limit.

Let \(c>0\), and take \(f\) Schwartz with smooth Fourier transform supported compactly in \((-c,c)\), using phase \(e^{-ix\xi}\). Set \(f_j(s)=\sum_{m\in\mathbb Z} f((s-s_j+2\pi m)/\delta_j)\). These have bounded \(\dot H^{1/2}\) norms and lie in the range of \(\Pi_{N_j}\), \(N_j=\lfloor c/\delta_j\rfloor\), for all large \(j\): their coefficients are \(\delta_j(2\pi)^{-1}e^{-iks_j}\widehat f(k\delta_j)\). Let \(u_j=T f_j\), with representative from the ordinary circle Hilbert integral in conformal coordinates. Then
\[
 \sup_j\|u_j\|_\infty<\infty,\qquad
 u_j(s_j+\delta_j x)\longrightarrow
     (H_{\mathbb R}(f\circ g^{-1}))(g(x))=:T_gf(x). \tag{4}
\]
For completeness, cut the conformal angle input off in a fixed-size small angular neighborhood of \(\theta_j\). Uniform continuity of \(q\) keeps the smaller chart in \(|s-s_j|<\pi/2\) in its lift; away from a smaller neighborhood the arclength distance from \(s_j\) is uniformly positive. The discarded input has \(C^\eta\) norm vanishing at every power of \(\delta_j\), with perhaps smaller fixed \(\eta>0\), by the global Hölder bound for \(q\) and rapid decay of all derivatives of the periodized \(f_j\) away from \(s_j\). Its circle Hilbert transform is uniformly negligible by subtraction in the singular integral.

In the chart put \(\theta=\theta_j+\epsilon_j w\). The cutoff input tends to \(f(g^{-1}(w))\) locally uniformly, and is bounded by \(C_M(1+|w|)^{-M}\) for arbitrary \(M\), from the lower power growth of \(|g_j^{-1}(w)|\) and rapid decay of \(f\). This also bounds the other period terms: on this chart \(x=g_j^{-1}(w)\) satisfies \(|x|\le\pi/(2\delta_j)\), so the other period translates have absolute argument at least \(|x|+c_0|m|/\delta_j\) for \(m\ne0\) and some \(c_0>0\). The same rapid bound holds for the derivatives of the periodized profile as a function of \(x\). Combining this with (3), and the fact that both \(g_j^{-1}(w)\) and \(g_j^{-1}(w+u)\) are far from zero with the same sign for large \(|w|\), gives a global \(C|u|^\eta\) modulus for \(w\)-increments \(|u|\le1\); smooth angular cutoff multiplication preserves it. Thus the input has angular \(L^1\) norm \(O(\epsilon_j)\). Split the circle Hilbert integral at angular distance \(\epsilon_j\): near its singularity subtract the center value and use the modulus, and on the rest use \(O(\epsilon_j^{-1})\) times the \(L^1\) norm. This proves the first part of (4). The second follows in the rescaled integral from \(g_j(x)\to g(x)\), the convergence of \(\epsilon_j\cot(\epsilon_j a/2)\) to \(2/a\), the uniform positive Hölder modulus at the moving singularity, and the rapid bound on the distant rescaled tail. These also justify the same principal value representative on the line.

Now take Schwartz \(\psi\) with Fourier transform smooth and compactly supported outside \([-c,c]\) and periodize it as above. Its low projection vanishes, and \(\delta_j^{-1}\psi_j\) has bounded \(\dot H^{-1/2}\) norm: its coefficients are bounded, supported at \(|k|\asymp\delta_j^{-1}\), and the squared norm has weights \(1/|k|\). By (2), \(\delta_j^{-1}\int u_j\overline{\psi_j}\,ds\to0\). Unfolding the periods and setting \(s=s_j+\delta_j x\) gives \(\int_\mathbb R u_j(s_j+\delta_j x)\overline{\psi(x)}\,dx\); by (4) this tends to \(\int T_g f\,\overline\psi\). Therefore \(T_g\) preserves the band \([-c,c]\), for every \(c>0\).

## 3. A quasisymmetry with this exact band property is affine

Composition by \(g,g^{-1}\) acts boundedly and symplectically on real-line \(\dot H^{1/2}\) by the real-line version of Nag–Sullivan (transport by the conformal half-plane-to-disk map, or the same Dirichlet extension argument using Beurling–Ahlfors). Here the continuous symplectic form is the derivative pairing \(\omega(f,h)=\int f'h\) for smooth real data; its complexification gives the same nondegenerate low/high duality. The Hilbert transform preserves it, as is immediate from Fourier multipliers. Hence \(T_g=C_g H_{\mathbb R} C_{g^{-1}}\) is bounded and symplectic, where \(C_g f=f\circ g\), and \(T_g^2=-I\) modulo constants. Density extends the frequency-band preservation from the Schwartz tests in §2 to the full low subspace. It actually preserves high bands too: the high subspace is the \(\omega\)-orthogonal complement of the low one, and \(T_g\) maps the low one onto itself by \(T_g^2=-I\). Thus \(T_g\) commutes with all Fourier projections to \([-c,c]\), and with \(\partial_x^2\) by the spectral calculus for the multiplier \(-\xi^2\).

Off the diagonal its kernel is the distribution
\[
 K(x,y)=\frac{1}{\pi}\frac{dg(y)}{g(x)-g(y)}
\]
in \(y\), locally integrated against \(dx\) in \(x\). This follows by changing variables in the ordinary Hilbert integral for compactly supported test input and \(x\) outside that support; it does not assume \(g\) absolutely continuous. Commutation implies \((\partial_x^2-\partial_y^2)K=0\) there. To fix the possible polynomial ambiguity from homogeneous Fourier space, for smooth compactly supported \(f\) both \(T_g f\) and \(T_g f''\) have bounded representatives tending to zero at infinity, by the off-support kernel and \(g(\pm\infty)=\pm\infty\). Thus any polynomial in \(T_g f''-\partial_x^2 T_g f\) must vanish, by pairing it with translates of a compact test of nonzero mean. The exact kernel equation off diagonal follows by testing in disjoint \(x,y\) intervals.

Here is a local regularity bootstrap before using the kernel expansion. Fix a bounded interval of \(y\)'s, and choose \(\phi\ge0\) smooth nonzero supported in a compact interval strictly to its right. Integrating the kernel equation against \(\phi(x)\) gives
\[
 \partial_y^2[W(g(y))\,dg(y)]=W_2(g(y))\,dg(y),\qquad
 W(z)=\int\frac{\phi(x)}{g(x)-z}\,dx,\quad
 W_2(z)=\int\frac{\phi''(x)}{g(x)-z}\,dx .
\]
These are smooth in \(z\) on the local range and \(W>0\). A distribution whose second derivative is a Radon measure is represented locally by a continuous function (integrate the measure twice and add an affine function). Hence \(W(g)dg\) has a continuous density, so \(g\) is \(C^1\). The displayed right side then has continuous density, giving a \(C^2\) density on the left. Iterating this argument gives \(g\in C^\infty\).

On an interval where \(g'>0\), put \(h=x-y\), \(U=g''/g'\). Expanding the kernel (omitting \(1/\pi\)) at the diagonal,
\[
 \frac{g'(y)}{g(y+h)-g(y)}
   =h^{-1}-\frac{U(y)}2+\left(\frac{U(y)^2}{12}-\frac{U'(y)}6\right)h+O(h^2).
\]
The constant coefficient in the kernel equation \((2\partial_h\partial_y-\partial_y^2)K=0\) gives \((U^2+U')'=0\). Equivalently \(g'''=\kappa g'\) on that interval for a constant \(\kappa\). Since \(g\) is increasing there is at least one component of \(\{g'>0\}\); at a finite endpoint \(g'=g''=0\) by \(g'\ge0\), impossible by uniqueness for \(y''=\kappa y\), \(y=g'\), on that component. Thus \(g'>0\) everywhere and \(\kappa\) is global. If \(\kappa<0\), no nonzero sinusoidal derivative stays positive. If \(\kappa=0\), positivity of the affine derivative on the entire line makes \(g\) affine. If \(\kappa>0\), \(g'=a e^{\sqrt\kappa x}+b e^{-\sqrt\kappa x}\); positivity and surjectivity of \(g\) force \(a,b>0\). This is not globally quasisymmetric, since the adjacent equal interval ratios at a fixed center different from the unique center where the two exponential coefficients balance tend to the coefficient ratio as the intervals grow, and these ratios are unbounded as the center varies. Equivalently take the intervals \([0,t]\) and \([t,2t]\): their images have unbounded ratio as \(t\to\infty\). Therefore the normalized \(g\) is the identity.

Every local blow-up limit in §2 is now the identity. If (1) failed, choose the centers and scales of its failure; by normalization \(g_j(1)=1\) while \(-g_j(-1)\) stays away from one along a subsequence by quasisymmetry. Passing to a limit contradicts the identity conclusion.

## 4. A non-corner example

For a sufficiently small fixed \(\varepsilon>0\), define \(F(0)=0\) and \(F'(z)=\exp(\varepsilon (1-z)^i)\) on the unit disk, with \(\arg(1-z)\in(-\pi/2,\pi/2)\). Then \(\|F'-1\|_\infty<1/2\), so \(F\) is bi-Lipschitz there by integration on straight segments, including its continuous boundary extension. Its boundary is analytic except at \(F(1)\), where it is still a Lipschitz graph: near \(\theta=0\) the imaginary component of \(i e^{i\theta}F'(e^{i\theta})\) is bounded below and the real component bounded. At \(F(1)\) no one-sided tangent exists. For instance, for \(\theta_j=e^{-2\pi j}\), the limits of
\((F(e^{i\theta})-F(1))/(i\theta)\) at \(\theta=\theta_j\) and at \(e^{-\pi}\theta_j\) are \(1\pm\varepsilon e^{\pi/2}/(1+i)+O(\varepsilon^2)\), with different arguments. This follows by integrating the boundary derivative and substituting \(\theta r\).

The conformal arclength \(q\) is also not asymptotically symmetric. By dominated convergence and \(q'(\theta)=|F'(e^{i\theta})|\), the right and left arclength increments of angular length \(\theta_j\), divided by \(\theta_j\), tend respectively to
\[
 I_\pm=\int_0^1 \exp\big(\varepsilon e^{\pm\pi/2}\cos(\log r)\big)\,dr .
\]
Indeed \(\arg(1-e^{i\theta})\to\mp\pi/2\) on the two sides. Expanding gives \(I_+-I_-=\tfrac12\varepsilon(e^{\pi/2}-e^{-\pi/2})+O(\varepsilon^2)>0\). For blow-ups of \(p=q^{-1}\) at center zero and arclength scales \(q(\theta_j)-q(0)\), the normalized maps send \(1\) to \(1\) and the point tending to \(-I_-/I_+\ne-1\) to \(-1\). Hence \(p\) has a nonidentity tangent and the theorem excludes smooth Steklov-isospectrality. This example has an oscillatory junction, not a wedge angle.
