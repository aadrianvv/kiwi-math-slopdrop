# Rigidity and a smooth obstruction for relative Riesz truncations

Private manuscript for independent review. Let \(R_1\) be the first Riesz transform on \(\mathbb R^d\), \(d\ge2\), with multiplier \(-i\xi_1/|\xi|\), using \(\widehat f(\xi)=\int e^{-ix\cdot\xi}f(x)\,dx\). For a convex body \(K\) with \(0\in\operatorname{int}K\), let \(T_{rK}\) truncate its kernel to \(\mathbb R^d\setminus rK\), and let \(T_K^\ast f=\sup_{r>0}|T_{rK}f|\). Fix \(1<p<\infty\).
 
1. The fixed-shape relative estimate \(\|T_Kf\|_p\le C_{K,p}\|R_1 f\|_p\) holds **if and only if** \(K\) is invariant under the reflection \((x_1,y)\mapsto(-x_1,y)\).
2. If \(\partial K\) is smooth with everywhere positive principal curvatures, that same reflection is necessary and sufficient for \(\|T_K^\ast f\|_p\le C_{K,p}\|R_1 f\|_p\).
3. Positive curvature cannot be dropped even for smooth strictly convex reflection-symmetric bodies: in each \(d\ge2\) a single \(C^\infty\) strictly convex example fails the maximal relative estimate for every finite \(p>1\). In the plane the analytic body \(K_m=\{(x_1,y):x_1^m+y^2\le1\}\), with even \(m\ge4\), already fails for \(1<p\le m/3\).

These are relative-to-\(R_1f\) statements, not claims that the usual maximal truncations are unbounded on \(L^p\). The classical relative estimates and the multiplier zero-set obstruction of Mateu–Orobitg–Pérez–Verdera concern changes of kernel under **round** truncation; compare [Mateu–Orobitg–Pérez–Verdera, New estimates for the maximal singular integral, arXiv:0904.3379](https://arxiv.org/abs/0904.3379), and [Liu, truncated Riesz norm](https://arxiv.org/abs/2306.07406). These references are priority context; our goal here is the geometry of varying the truncation body with the first Riesz kernel fixed. Targeted searches did not locate the exact shape characterization or smooth relative-maximal obstruction. No endpoint or all-shapes maximal sufficiency is claimed.

## 1. Fixed-shape necessity

Write \(P(x)=c_d|x|^{-(d-1)}\) with \(\widehat P=|\xi|^{-1}\); the Riesz kernel is \(-\partial_1P\). Subtracting a small centered ball \(B\subset K\) defines the principal-value distribution \(S_K={\bf1}_K(-\partial_1P)\) unambiguously: use the ordinary difference for \(K\setminus B\) plus the principal value on \(B\). This is a compactly supported distribution and its multiplier is smooth. Projection to the \(y\)-space gives the compact integrable function
\[
 q_K(y)= c_d\left[(a(y)^2+|y|^2)^{-(d-1)/2}-(b(y)^2+|y|^2)^{-(d-1)/2}\right]
\]
on nonempty vertical fibers \([a(y),b(y)]\), and zero elsewhere. The centered-ball contribution to this projection is zero by oddness; near \(y=0\) both fiber endpoints are bounded away from zero since \(B\subset K\), so the displayed difference is bounded there. Away from \(y=0\) it is locally bounded as well. Thus on \(\{\xi_1=0,\ \eta\ne0\}\) the truncation multiplier is \(-\widehat q_K(\eta)\). If the relative inequality holds, this must vanish there. For example wave packets with Fourier support shrinking to \((0,\eta)\) give, after spatial rescaling and modulation, the two multiplier values in \(L^p\): the rescaled smooth multipliers with compactly supported smooth packet converge with all derivatives. The \(R_1\) multiplier is zero while the truncation multiplier would be nonzero. By continuity and Fourier uniqueness \(q_K=0\). Consequently the interval endpoints obey \(a(y)=-b(y)\) for almost every fiber of positive length. The two convex bodies \(K\) and its reflection agree a.e., hence agree as closures of their interiors.

## 2. Fixed-shape sufficiency

Assume that \(K\) has the reflection. Its fibers over the compact convex projection \(D\subset\mathbb R^{d-1}\) are \([-a(y),a(y)]\), \(a\) nonnegative concave; extend \(a=0\) off \(D\). Then
\[
 F_K(x_1,y)=c_d\bigl(|y|^2+\max\{x_1^2,a(y)^2\}\bigr)^{-(d-1)/2},
 \qquad T_K= -\partial_1 F_K*
\]
in distributions. This last equality follows on each fiber by differentiating the continuous clipped function in \(x_1\), with no endpoint atoms. The denominator is bounded below by the squared inradius about 0, including inside \(K\).

The function \(F_K-P\) is supported in \(K\), and \(F_K\) is locally BV. Indeed the extension of \(a\) has bounded variation on every coordinate line, bounded by \(2\sup a\) on lines meeting \(D\) (nonnegative concavity makes the function unimodal; include possible endpoint jumps). Integrating those variations over the bounded orthogonal projections gives the corresponding derivative measures. Squaring, taking the displayed maximum, and composing with the negative power on an interval bounded away from zero preserve local BV. At spatial infinity subtract the smooth reference \(P_1(x)=c_d(1+|x|^2)^{-(d-1)/2}\), so \(D_K:=F_K-P_1\) is globally BV and in \(L^1\): outside a large ball it is \(O(|x|^{-d-1})\) with derivative \(O(|x|^{-d-2})\).

Set \(\mu_K=(-\Delta)^{1/2}F_K\). The distribution \((-\Delta)^{1/2}P_1\) is the ordinary height-one Poisson probability kernel (the harmonic extension of \(P\) to the upper half-space is \(c_d(t^2+|x|^2)^{-(d-1)/2}\)). Thus, using multipliers,
\[
 \mu_K* g = \mathrm{Pois}_1*g+\sum_{j=1}^d R_j\bigl((\partial_jD_K)*g\bigr),\qquad
 T_K f=\mu_K*(R_1 f).
\]
Indeed \((-\Delta)^{1/2}=\sum_j R_j\partial_j\), and the first Riesz multiplier times \(|\xi|\widehat F_K\) is \(\widehat{-\partial_1F_K}\). These products are ordinary multipliers because \(P-F_K\in L^1\) is compactly supported and \(\widehat F_K=|\xi|^{-1}-\widehat{(P-F_K)}\). The derivative measures have finite total variation, proving the fixed-shape bound by Young and the usual \(L^p\) boundedness of the Riesz transforms. Dilating gives \(T_{rK}f=\mu_{K,r}*(R_1 f)\) with multiplier for \(\mu_{K,r}\) equal to \(m_K(r\xi)\), \(m_K(\xi)=1-|\xi|\widehat{P-F_K}(\xi)\).

## 3. Smooth positively curved shapes

For a smooth positively curved \(K\) with the reflection, \(a(y)^2\) is smooth up to the projected rim. Away from the rim, the upper graph is obtained by the implicit function theorem since the \(x_1\)-component of its normal is nonzero: otherwise the supporting plane is vertical and contains the pair of reflected points, contrary to strict convexity. At a rim point use the smooth signed distance in a collar of \(\partial K\); it is even in \(x_1\). An even smooth function of \(x_1\) is a smooth function of \(x_1^2\) for \(x_1^2\ge0\) (Taylor with remainders to each order, with a smooth extension across 0). Its derivative in the squared variable at the rim is nonzero by positive curvature in the tangent \(x_1\)-direction. Solve for \(a^2\) by the implicit function theorem. A finite cover gives uniform derivative bounds. In particular \(F_K\) is uniformly Lipschitz and piecewise \(C^2\) on compact sets up to \(\partial K\), with the inside formula depending only on \(y\).

The symmetric-truncation integral for \((-\Delta)^{1/2}F_K\) is locally bounded by \(C(1+|\log\operatorname{dist}(x,\partial K)|)\) off the boundary: cancel the linear Taylor term on the ball of radius half this distance, use the Lipschitz estimate from there to radius one, and boundedness thereafter. This bound holds uniformly for the approximating integrals with deleted balls, so it also identifies the distribution as a function in \(L^q_\mathrm{loc}\) for every finite \(q\); the log is integrable to all powers in a smooth collar. Outside a large ball the exact formula \(\mu_K=\delta_0-(-\Delta)^{1/2}(P-F_K)\), with \(P-F_K\ge0\) compactly supported in \(L^1\), gives \(|\mu_K(x)|\le C|x|^{-d-1}\). On \(|x|\le C_0\) apply Hölder to the dilated kernel with \(q=p_0/(p_0-1)\) for any \(1<p_0<p\); on the complement sum annuli with the tail bound. Pointwise this yields
\[
 \sup_{r>0}|\mu_{K,r}*g|\le C_{K,p_0}
  \bigl(M(|g|^{p_0})\bigr)^{1/p_0}
\]
(with the ordinary Hardy–Littlewood maximal \(M\)). Its \(L^p\) boundedness proves the maximal conclusion. Necessity follows already from a single truncation.

## 4. One-dimensional restriction and the flat-edge obstruction

Suppose a maximal **relative** estimate holds. For each finite list of radii it implies
\[
 \|\max_i |\mu_{K,r_i}*g|\|_{L^p(\mathbb R^d)}\le C\|g\|_p
\]
initially for \(g=R_1 f\), then all \(g\) by density and the fixed-shape bounds. For density use Schwartz functions with compact Fourier support off the plane \(\xi_1=0\), where the multiplier inverse is smooth. They are dense: remove shrinking low-frequency bands in the first coordinate by smooth cutoffs (convergence on product \(L^1\cap L^p\) functions by Young and then on \(L^p\)), and cut off large frequencies by an approximate identity.

Restrict the multipliers to the frequency line \(\xi=(0,\eta,0,\ldots,0)\), preserving the bound for finite maxima. To see this directly, test \(g(x)=\phi(x_\perp/R)u(x_2)\), where \(x_\perp\in\mathbb R^{d-1}\) here comprises every coordinate except \(x_2\), and \(\widehat\phi,\widehat u\) are smooth compactly supported with \(\widehat u\) off zero. At \(x_\perp=RX\), the multiplier becomes \(m_K(r_i\xi_\perp/R,r_i\eta)\) on the fixed Fourier supports. For fixed radii, these functions converge with every derivative to their restrictions, since \(m_K\) is smooth away from zero. Therefore the rescaled outputs converge in Schwartz topology to \(\phi(X)\bar\mu_{K,r_i}u(x_2)\). Cancel \(\|\phi\|_p\). Monotone passage through finite sets of rational radii gives the same bound for all \(r>0\) for these \(u\) (the outputs are continuous in \(r\)).

Write
\[
 S(y)=\int_{\mathbb R^{d-1}}(P-F_K)(x_1,y,z)\,dx_1dz,
 \qquad \psi=Hu
\]
with \(H\) the ordinary one-dimensional Hilbert transform. Then \(S\in L^1\) is compactly supported, and on the restricted line the quotient multiplier is \(1-|\eta|\widehat S(\eta)\). In physical space its output at the moving point \(y=r\) is
\[
 (\bar\mu_{K,r}u)(r)
  =u(r)-\langle S',\psi(r(1-\cdot))\rangle
  =u(r)-\int_0^{2r}S(1-v/r)\psi'(v)\,dv ,
\tag{*}
\]
where the last formula is for shapes whose \(y\)-projection lies in \([-1,1]\). The scaling of \(S'\) has multiplier \(ir\eta\widehat S(r\eta)\); the distributional integration by parts justifies the formula even at a singularity of the marginal near zero.

For the planar \(K_m\), \(c_2=1/(2\pi)\), \(a(y)=(1-y^2)^{1/m}\) for \(|y|\le1\), and
\[
 S(y)=\frac{1}{\pi}\left[
  \operatorname{arsinh}\frac{a(y)}{|y|}
  -\frac{a(y)}{\sqrt{a(y)^2+y^2}}\right].
\]
Since \(\operatorname{arsinh}t-t/\sqrt{1+t^2}=t^3/3+O(t^5)\), we get \(S(1-v)\sim b_m v^\alpha\) with \(b_m=2^{3/m}/(3\pi)>0,\ \alpha=3/m\). In (*) multiplication by \(r^\alpha\) gives the limit \(-b_m\int_0^\infty v^\alpha\psi'(v)dv=b_m\alpha\int_0^\infty v^{\alpha-1}\psi(v)dv\). This is dominated convergence near the endpoint using \(C v^\alpha|\psi'(v)|\), and the part \(v\ge\delta r\) is rapidly small by the integrability of \(S\) and rapid decay of \(\psi'\). The last integral is nonzero for a suitable \(\psi\) with smooth even nonnegative nonzero Fourier transform compactly supported off zero, since \(0<\alpha<1\) and the Fourier cosine integral of \(v_+^{\alpha-1}\) there is \(\Gamma(\alpha)\cos(\pi\alpha/2)|\eta|^{-\alpha}\). Set \(u=-H\psi\), also Schwartz with frequency support off zero. Therefore the restricted supremum is bounded below by a nonzero constant times \(y^{-\alpha}\) on all sufficiently large \(y\), violating the claimed \(L^p\) bound if \(\alpha p\le1\). The polynomial level defining \(K_m\) has nonvanishing gradient at its boundary, and the body is analytic and strictly convex.

Finally let \(\varphi\) be even, smooth, proper and strictly convex, with \(\varphi(x)=e^{-1/x^2}\) for sufficiently small \(x\ne0\), \(\varphi(0)=0\). Such an extension follows by extending its positive second derivative away from 0 and integrating. Take
\[
 K=\left\{(x_1,y,z):\ \varphi(x_1)+y^2+
              \sum_{\ell=1}^{d-2}\varphi(z_\ell)\le1\right\}.
\]
It is smooth, strictly convex, and reflected in \(x_1\); the gradient is nonzero at the level one. Put \(u_0=1-y^2\) and \(b_0=(\log(1/u_0))^{-1/2}\) near \(y=1\). The section in \(z\) lies in \([-b_0,b_0]^{d-2}\). At each rescaled point \(z=b_0 w\) with all \(|w_\ell|<1\), \(\sum_\ell\varphi(z_\ell)=o(u_0)\), so the allowed \(x_1\)-half-height \(a(y,z)\) satisfies \(a(y,z)/b_0\to1\); everywhere the ratio is bounded by one (zero if the section is empty). Uniformly there, Taylor expanding \(P(x_1,y,z)-P(a(y,z),y,z)\) in \(x_1^2\) and \(a^2\) gives its integral over the fiber as \((2(d-1)c_d/3+o(1))a(y,z)^3\). Integrating in the rescaled \(z\)-box now gives
\[
 S(1-v)\sim c'_d(\log(1/v))^{-(d+1)/2},\qquad c'_d>0 .
\]
The same formula includes \(d=2\) with no \(z\) variables. In (*) multiply by \((\log r)^{(d+1)/2}\). For fixed \(v>0\) the weighted \(S(1-v/r)\) tends to \(c'_d\), and for \(0<v\le\sqrt r\) remains bounded uniformly (use \(\log(r/v)\ge\tfrac12\log r\)). The complementary portion is rapidly small as before, now using \(v\ge\sqrt r\). The limit of the weighted output is \(-c'_d\int_0^\infty\psi'(v)dv=c'_d\psi(0)\), nonzero with the same type of frequency test. The tail \((\log y)^{-(d+1)/2}\) is in no finite \(L^p\). This disproves the supposed maximal relative estimate for the single stated body in each dimension.
