# Gaussian boundary fluctuations in the many-sided Poisson line cell

19 December 2026. Companion to [the planar anisotropic sidedness and limit-shape theorem](bonnet-calka-reitzner-many-sided-poisson-line-cells.md), using its single exact typical-cell measure. Independent check requested. This concerns planar Poisson **line** cells, not Poisson–Voronoi cells.

## Statement

Use the companion's line intensity \(a(\theta)>0\), \(C^1\) and \(\pi\)-periodic, its \(b''+b=a\), \(q=\sqrt{a/b}\), \(T=\int_0^{2\pi}q\), and its limit body \(K_*\) with Steiner point zero and \(\mathcal H(K_*)=1\). Here \(\mathcal H(K)=\int a h_K\) is the mean number of lines hitting the body. Put
\[
 x(\theta)=T^{-1}\int_0^\theta q(\varphi)d\varphi,\qquad
 W(x)=v(\theta(x))/b(\theta(x)),\qquad
 M=\int_0^1 W(x)W(x)^{\mathsf T}\,dx .
\]
Then \(\int W=0\). Let \(\mathcal W_\perp\) be standard white noise on \(\mathbb R/\mathbb Z\) with its orthogonal projection onto \(\operatorname{span}\{1,W_1,W_2\}\) removed. Let \(N_0\) be independent standard normal. Set
\[
 d\mathcal M=\sqrt{3/2}\,d\mathcal W_\perp+N_0\,dx,\qquad
 J(x)=\int_0^x W(y)\,d\mathcal M(y).
\tag{1}
\]
The integrals are deterministic linear functionals of Gaussian white noise; \(J\) has a continuous version and closes, \(J(0)=J(1)=0\). Define \(F(\theta)=u(\theta)\cdot J(x(\theta))\) and
\[
 c(J)=\pi^{-1}\int_0^{2\pi}F(\theta)u(\theta)\,d\theta,\qquad
 H(\theta)=F(\theta)-c(J)\cdot u(\theta).
\]
For \(Z'\) either the typical or the Crofton cell, conditional on \(n\) sides, the centered body \(K_n=(Z'-s(Z'))/n\) satisfies
\[
  \sqrt n(h_{K_n}-h_{K_*})\Rightarrow H
  \quad\text{in }C(S^1).
\tag{2}
\]
In fact the whole right-continuous outward-normal support-point process has simultaneous fluctuations \(J(x(\theta))-c(J)\) (in Skorokhod topology with a continuous limit); the support derivative has the corresponding continuous limit \(H'\). In particular the mean-content-normalized body \((Z'-s(Z'))/\mathcal H(Z')\) has the same limit without the \(N_0\) term of (1). The latter term is exactly the independent Gaussian scale component \(N_0 h_{K_*}\) of (2).

In the isotropic case, for either cell,
\[
 n\left(1-\frac{4\pi |Z'|}{\operatorname{perim}(Z')^2}\right)
   \ \Rightarrow\ \frac32\sum_{m=2}^\infty
                      \frac{\chi^2_{2,m}}{m^2-1},
\tag{3}
\]
with independent chi-square variables. The series is integrable. This statement concerns the distributional limit; no convergence of its finite-\(n\) expectation is needed.

**Prior and scope.** [Hilhorst–Calka (2008), printed p.6 and §5, equations (5.1)–(5.5)](https://arxiv.org/pdf/0802.1869#page=22) already predict the isotropic fluctuation scale \(\sqrt n\) and corresponding Fourier covariance by their angular expansion (which the paper expressly calls nonrigorous). Also their \(\alpha=2\) Poisson–Voronoi model and [Hilhorst's 2005 Poisson–Voronoi perimeter process](https://arxiv.org/abs/cond-mat/0507567) are distinct processes. The contribution here is a conditional functional limit with uniform control of support points, its explicit anisotropic noise and scale separation, and the isoperimetric-deficit distribution. The companion's equivalent sidedness and first-order shape are inputs, not new claims here. No higher-dimensional or direction-atomic assertion is made.

## 1. Conditional bridge limit at exact vector closure

In the companion's exact angular/length disintegration, use a uniformly marked cyclic edge as anchor. In the normalized \(x\)-coordinate the anchor \(x_0\) starts uniform and the \(n\) gap fractions have Dirichlet(2) law \((G_i/\sum_jG_j)\) before the angular tilt. Set \(s_j=\sum_{i\le j}G_i/\sum_i G_i\); extend periodically in physical angle and put \(Q(t)=W(x_0+t)\), \(0\le t\le1\). For the proof let \(D_n\) interpolate the values \(\sqrt n(s_j-j/n)\) on the grid \(j/n\). Let \(E_i\) be independent unit exponentials before the length conditioning, and interpolate the paths from their partial sums
\[
 \begin{split}
 Y_n(j/n)&=n^{-1/2}\sum_{i=1}^{j} Q(s_{i-1})(E_i-1),\\
 A_n(j/n)&=n^{-1/2}\sum_{i=1}^{j} Q(s_{i-1})
                       -\sqrt n\int_0^{j/n}Q(t)\,dt .
 \end{split}
\tag{4}
\]
The exact length closure is \(A_n(1)+Y_n(1)=0\), since \(\int Q=0\). Here and below conditioning at zero means the Euclidean coarea density on the length fiber, not a positive-probability event.

For the unconditioned arrays, given the anchor, Donsker and Gamma normalization give \(D_n\Rightarrow D=B_1^0/\sqrt2\), for a standard Brownian bridge \(B_1^0\). A uniform Taylor expansion in (4) gives \(A_n\Rightarrow A(t)=\int_0^t Q'(s)D(s)\,ds\), jointly: the Riemann error is \(O(n^{-1/2})\); the remaining uniform error is bounded by the maximum scaled angular displacement times the modulus of continuity of \(Q'\) at the maximum angular displacement. For \(Y_n\) one can replace \(Q(s_{i-1})\) by \(Q((i-1)/n)\) in the unconditioned limit. Conditional on angles the error maximum has mean square at most \(C\max_j|s_j-j/n|^2\) by the martingale maximal inequality. For the deterministic coefficients, summation by parts and the exponential Donsker theorem give the joint limit \(Y(t)=\int_0^t Q(s)\,dB_2(s)\), independent of \(D\) given the anchor. All these weak limits hold jointly with the uniform anchor (periodic shifts have common bounds and continuous coefficients).

We claim that under the actual conditional typical cell law, \((D_n,A_n,Y_n)\) tends to \((D,A,Y)\) conditioned on \(C=A(1)+Y(1)=0\). Include the anchor as a coordinate. To see the required local conditioning, first take cylinder tests in the length path through a fixed time \(t_*<1\), allowing a bounded continuous test of the **entire** angular path as well. Split the length variables just after the last grid index used by the test. At given angles the centered remaining sum scaled by \(1/\sqrt n\) has a density converging uniformly to that of
\(\int_{t_*}^1 Q\,dB_2\), uniformly on the good event \(\mathcal E_n\) of the companion and in the anchor. Indeed this nonempty arc contains two separated nonparallel sectors, so for every Fourier vector a positive fraction of its length directions have a projection of magnitude at least a constant times its norm; the constants can depend on \(1-t_*\) but not on the array or anchor. Thus the same \((1+c|u|^2/n)^{-c'n}\) integrable characteristic bound and bounded-frequency quadratic expansion used for closure in the companion apply to the remainder. The remainder covariance converges uniformly to \(\int_{t_*}^1 QQ^{\mathsf T}\), positive definite uniformly in anchor.

In equations (3)–(4) of the companion the angular tilt is \(R_n f_{\theta,n}(0)\), the bounded sine/reparametrization weight times the unscaled closure density. Multiplying the unnormalized tilted numerator by \(n\) puts it in scaled closure coordinates. Integrating out the remaining exponentials replaces the point closure by their scaled remainder density evaluated at \(-A_n(1)-Y_n(j_*/n)\), where \(j_*\) is the split index. This is the ordinary convolution identity, also obtained directly by solving two remaining length columns in coarea. On good arrays the sine/reparametrization weight tends to one uniformly. The bad-array numerator is negligible by the companion's closure-density times angular-weight bound and Gamma concentration, since the test is bounded. The uniform remainder local limit together with the preceding unconditioned joint convergence gives, for each such test, exactly its Gaussian numerator weighted by the independent remaining Gaussian density. This is the Gaussian disintegration at \(C=0\). The normalizer is the density of \(C\) there: integration by parts gives
\[
 A(1)=-2^{-1/2}\int_0^1 Q\,dB_1,\qquad
 \operatorname{Cov} C=\tfrac32 M .
\]
The resulting density at zero is \(1/(3\pi\sqrt{\det M})\) independently of the anchor, agreeing with the sidedness calculation. This proves the claimed finite-dimensional convergence, including the anchor and angular coordinates.

For tightness, under good angular arrays the scaled full closure density is bounded uniformly; the same bad-array estimate and the nonzero normalizer transfer unconditioned angular tightness to the tilted law. For length paths split into two halves. Given good angles, the conditional **unnormalized** mass of any event observable in one half, times the scaled closure density, is bounded by a constant times its independent-law probability, by integrating the other half's density with uniformly bounded supremum. Both half arcs have positive length, so the preceding local-limit estimate applies to them. The unconditioned length paths, reset to zero at the start of the respective half, are uniformly tight in continuous-path space: independent centered increments with bounded coefficients and a uniform fourth moment give an increment fourth-moment bound \(C|t-s|^2\) with linear interpolation. On intervals of length at least \(1/n\) this follows by counting the contributing increments; on shorter intervals at most two fractional increments appear and the fourth moment is bounded by \(C n^2|t-s|^4\). Transfer the two modulus bounds using the half-density domination, integrate over angles and discard their negligible bad part. Concatenation gives tightness on the entire interval, including time 1. The angular Taylor expansion transfers by the already-established angular tightness. This proves the functional joint conditional limit.

## 2. Passing from edge index to outward normal

Let \(\Gamma_n\) be the length path divided by \(n\) and interpolated on the edge-index grid, starting at its first vertex. Its limit curve in the rooted coordinate is \(\gamma(t)=\int_0^tQ(s)ds\). At the \(\sqrt n\) scale its displacement in the edge-index coordinate tends to \(A+Y\) by (4), with at most \(O(n^{-1/2})\) deterministic interpolation-of-\(\gamma\) error.

At fixed normalized outward-normal coordinate \(s\) measured from the anchor, the right-continuous support point is the vertex after the last face normal at or below \(s\). Its index fraction \(t_n(s)\) is the generalized inverse of the cyclic angular grid, within \(1/n\). Uniformly in \(s\), under the conditional law,
\[
 \sqrt n(t_n(s)-s)+D_n(s)\longrightarrow0
 \quad\text{in probability}.
\tag{6}
\]
Indeed from adjacent gap endpoints the scaled error with \(D_n(t_n(s))\) is bounded by \(\sqrt n\) times the maximum gap plus \(O(n^{-1/2})\). This tends to zero by tightness and continuity of \(D_n\)'s limit (adjacent scaled jumps differ by its modulus at \(1/n\), plus \(n^{-1/2}\)). The replacement by \(D_n(s)\) follows from the same tightness and the unscaled uniform inverse convergence. At a face normal one could instead choose the other endpoint; the difference is its side length divided by \(n\), whose maximum at the \(\sqrt n\) scale tends to zero by tightness and continuity of the length path displacement limit. Treat the endpoints of the normalized circle periodically.

By (6) and \(\gamma'=Q\), composing the length path with \(t_n\) changes the fluctuation limit to
\[
 A(t)+Y(t)-Q(t)D(t)
   =\int_0^t Q(s)\,d\big(B_2(s)-B_1^0(s)/\sqrt2\big),
\tag{7}
\]
under closure; the equality is integration by parts. The support at a direction is the normal evaluation of its support point. The left/right support derivatives are the corresponding tangential evaluations, as follows directly by differentiating each active vertex's support off the face normals and taking one-sided values there.

In (7), the scalar Gaussian noise covariance on test functions \(g,h\) is
\[
  \frac32\int gh-\frac12\int g\,\int h .
\]
Its mean mode is an independent standard normal and the other modes are white noise of variance \(3/2\) restricted to mean-zero functions. Since \(\int Q=0\), closure says exactly that the two projections onto \(Q_1,Q_2\) vanish. Gaussian regression thus identifies the noise in (7) with (1), written in the circular coordinate starting at \(x_0\). Covariance and projections commute with changing the integration basepoint, and the integral over the full circle is zero. Consequently different starting points change \(J\) only by a constant vector in the global \(x\) coordinate. This constant adds a linear support function and is canceled by Steiner centering. There is therefore no random-phase Gaussian mixture in (2). The limits in the normal and tangential coordinates are \(H\) and \(H'\): in fact \(dJ\) is tangent-valued, so \(d(u\cdot J)/d\theta=v\cdot J\) distributionally and the latter is continuous. All steps apply in Skorokhod topology to the support-point paths (or via their uniform approximation by a sequence with continuous limit), and in uniform topology to the continuous support functions.

The Crofton conditional law of centered shapes is the typical law tilted by area. The companion's limit shape and uniform area moments imply that the density \(|Z|/\mathbb E[|Z|\mid n]\) tends to one in \(L^1\) under the typical conditional law. The two centered conditional laws are therefore asymptotically equal in total variation, also after the same \(n\)-dependent fluctuation map. This gives both assertions for \(Z_0\).

## 3. Scale splitting and the isotropic deficit law

The mean noise \(N_0\,dx\) in (1) gives \(N_0\) times the limit shape's rooted support points, hence \(N_0 h_{K_*}\) after centering. Alternatively, for every smooth angle test \(\varphi\), the shape equation is
\[
 \int_0^{2\pi}(\varphi''+\varphi) H\,d\theta
           = \int_0^1 \frac{\varphi(\theta(x))}{b(\theta(x))}\,d\mathcal M(x).
\tag{8}
\]
Indeed the distribution \(H''+H\) is the tangential component of \(dJ\); the Steiner linear term has zero \(H''+H\). Taking \(\varphi=b\) shows \(\int a H=N_0\). Since \(\mathcal H(K_*)=1\), dividing each centered polygon by \(\mathcal H(Z')\) instead of \(n\) therefore removes exactly \(N_0 h_{K_*}\) from the support fluctuation, with the analogous tangential statement. The removed scale mode is independent of the residual noise.

In the isotropic case \(a=b=\lambda\) and \(x=\theta/(2\pi)\). Denote the residual support fluctuation by \(\widetilde H\). The orthogonal projection removes the constant and first harmonics. In the real orthonormal basis \(\sqrt2\cos(2\pi m x),\sqrt2\sin(2\pi m x)\) of the higher modes, (8) gives the coefficients of \(\widetilde H\) as independent centered normals with variance \(3/[8\pi^2\lambda^2(m^2-1)^2]\) for \(m\ge2\).

Let \(\widetilde h_n\) be the support function normalized by \(\mathcal H(Z')=\lambda\,\operatorname{perim}(Z')\), with Steiner point removed, and let \(r_*=1/(2\pi\lambda)\). Set \(G_n=\sqrt n(\widetilde h_n-r_*)\). The exact perimeter normalization gives \(\int G_n=0\). The planar support area identity \(|K|=\frac12\int(h_K^2-(h_K')^2)\,d\theta\), valid for polygons as well, gives the **exact** scaled area deficit \(\frac12\int[(G_n')^2-G_n^2]\,d\theta\). Both the functions and their right derivatives converge jointly in distribution to \((\widetilde H,\widetilde H')\), with continuous limits. Consequently the latter integral converges in law to \(\pi\) times the sum over \(m\ge2\) of \((m^2-1)\) times the two squared mode coefficients. The perimeter of the normalized polygon is \(1/\lambda\); multiplying by \(4\pi\lambda^2\) converts the area deficit to the dimensionless isoperimetric deficit. Substitution of the coefficient variance gives exactly (3).
