# Sharp norm growth for every nonconstant homogeneous phase

For a real smooth degree-zero homogeneous phase on punctured Euclidean space, either the phase is constant or the corresponding multipliers have the full possible power growth. The lower bound is also sharp uniformly in the Lebesgue exponent. This answers the two residual questions raised by Bulj after the generic result; it is not a new disproof of Maz’ya's original proposed estimate.

**Theorem.** Let \(d\ge2\) and let \(\Phi\in C^\infty(\mathbb R^d\setminus\{0\};\mathbb R)\) satisfy \(\Phi(a\xi)=\Phi(\xi)\) for \(a>0\). Let \(T_\lambda\) have Fourier multiplier \(e^{i\lambda\Phi(\xi)}\). If \(\Phi\) is nonconstant, there are \(0<c\le C<\infty\), depending only on \(d,\Phi\), such that simultaneously for \(1<p<\infty\), \(p^*=\max\{p,p/(p-1)\}\), and real \(|\lambda|\ge1\),
\[
 c(p^*-1)|\lambda|^{d|1/p-1/2|}
 \ \le\ \|T_\lambda\|_{L^p\to L^p}\
 \le C(p^*-1)|\lambda|^{d|1/p-1/2|}.
\]
Also \(\|T_\lambda\|_{L^1\to L^{1,\infty}}\asymp_{d,\Phi}|\lambda|^{d/2}\) for these \(\lambda\). A constant phase gives a scalar of modulus one. The result concerns real-valued globally smooth phases (not a circle-valued phase without a real lift, and not symbols with an axis of singularities).

The upper bounds are already [Bulj–Kovač, Theorem 2(a)](https://arxiv.org/pdf/2203.04035#page=2). Only the lower bounds for all nonconstant phases, with this joint dependence, are at issue.

## 1. A nonconstant phase has an invertible Hessian somewhere

In fact \(C^2\) suffices for this lemma. Write \(H(\xi)=D^2\Phi(\xi)\). Euler's identity and differentiation give
\[
 H(\xi)\xi=-\nabla\Phi(\xi),\qquad
 |\nabla\Phi(\xi)|\le \|\nabla\Phi|_{S^{d-1}}\|_\infty/|\xi|,
\]
where the norm denotes the ambient gradient restricted to the sphere.

Suppose the maximal rank \(r\) of \(H\) is \(<d\). If \(r=0\), the gradient is constant on the connected punctured space and must vanish by its decay, a contradiction. If \(r>0\), the open maximal-rank locus contains a point \(\xi_0\) with \(\nabla\Phi(\xi_0)\ne0\): an identically zero gradient on that open locus would make \(H=0\) there. Choose fixed orthogonal coordinates \((x,y)\in\mathbb R^r\times\mathbb R^{d-r}\) such that \(A=\Phi_{xx}\) is invertible at \(\xi_0\). Such coordinates exist because \(H\) is symmetric.

On any small neighborhood where \(A\) is invertible, use the coordinate change \((x,y)\mapsto(\eta=\Phi_x(x,y),y)\) and the partial Legendre function
\[
 G(\eta,y)=\Phi(x(\eta,y),y)-\eta\cdot x(\eta,y).
\]
Then \(G_\eta=-x,\ G_y=\Phi_y,\ G_{\eta\eta}=-A^{-1}\). The Schur complement gives
\(G_{yy}=\Phi_{yy}-\Phi_{yx}A^{-1}\Phi_{xy}=0\), since the rank equals \(r\) throughout this neighborhood. On a small product in the new coordinates it follows that
\[
 G(\eta,y)=a(\eta)+b(\eta)\cdot y.
\]
If only \(C^2\) regularity is assumed, the coefficients are \(C^2\) by evaluation at a fixed \(y\) and at \(d-r\) nearby independent shifts. Consequently a local fixed-\(\eta\) slice is an open part of an affine plane, parametrized by \(y\) through \(x=-G_\eta\). It is a constant full-gradient slice, since \(\nabla\Phi=(\eta,b(\eta))\). Its tangent is \(\ker H\) by dimension, and \(A^{-1}=-G_{\eta\eta}\) varies affinely in \(y\) along this slice.

Choose \(v\ne0\) in \(\ker H(\xi_0)\). The affine line \(\ell(s)=\xi_0+sv\) misses the origin, since \(H(\xi_0)\xi_0=-\nabla\Phi(\xi_0)\ne0\). Let \(I\) be the connected component containing zero of \(\{s:\det A(\ell(s))\ne0\}\). The set of \(s\in I\) with \(H(\ell(s))v=0\) is closed in \(I\); it is also open in \(I\), because the affine gradient slice at such a point contains a local segment of \(\ell\). Thus the whole line segment indexed by \(I\) has constant full gradient. In each local chart along it, the entries of \(A(\ell(s))^{-1}\) are affine in \(s\), since \(y\) is affine in \(s\). A function locally affine on a connected interval is affine on the interval, so the inverse matrix has a finite limit at each finite endpoint of \(I\). The matrices \(A(\ell(s))\) have a limit there by smoothness away from the origin, and multiplication still gives the identity at the endpoint. Therefore \(I\) has no finite endpoint. This is the graph case of the affine relative-nullity continuation phenomenon (cf. [Ferus, 1971](https://doi.org/10.1307/mmj/1029000589)); this argument does not assume the punctured graph itself is complete.

The constant gradient on the whole line now tends to zero at infinity, a contradiction to its value at \(\xi_0\). This proves the lemma. In particular, the geometric part is stronger than requiring a nondegenerate spherical extremum and does not require the phase to be Morse or generic.

## 2. Stationary phase controls the total angular kernel mass

Use the Fourier convention with inverse phase \(x\cdot\xi\); harmless constants are absorbed. It suffices to take \(\lambda>0\), since reflection combined with complex conjugation conjugates \(T_\lambda\) to \(T_{-\lambda}\) and is an isometry of the spaces in question. Let \(\xi_*\) be a point of invertible Hessian. Then \(\nabla\Phi(\xi_*)\ne0\) by Euler's identity. On a small relatively compact neighborhood \(U\) of \(\xi_*\), the gradient map is a diffeomorphism onto its image. Choose a smooth bump \(\widehat h=\chi\ge0\) supported in \(U\), with positive value at \(\xi_*\). There is an open ball \(V\) with compact closure in \(-\nabla\Phi(U)\), bounded away from zero, on which the inverse stationary points stay where \(\chi\ge c_0>0\). Uniform stationary phase in the nondegenerate critical point of \(\Phi(\xi)+v\cdot\xi\) yields
\[
 |T_\lambda h(\lambda v)|\ \ge\ c_1\lambda^{-d/2}\quad(v\in V,\ \lambda\ge\lambda_0).
\]
Indeed the leading coefficient is continuous and bounded away from zero, and the remainder is \(O(\lambda^{-d/2-1})\), uniformly on the closure of \(V\); the rest of the bump is nonstationary. This is the classical stationary-phase step used also in [Bulj 2024, Section 3](https://arxiv.org/pdf/2308.10582#page=6). It already gives the sharp weak \(L^1\) lower bound for large \(\lambda\) using this fixed Schwartz input. It also gives
\[
 \int_{\lambda V}|T_\lambda h(x)|\,dx\ \ge\ c_2\lambda^{d/2}. \tag{1}
\]

Let \(K_\lambda\) be the inverse Fourier transform of the multiplier, as a tempered distribution. Off zero it is a smooth function and by homogeneity it can be written
\[
 K_\lambda(x)=|x|^{-d}\,\Omega_\lambda(x/|x|).
\]
There may be a distribution supported at zero, irrelevant to the following off-support tests. For completeness, the off-zero smoothness follows by a smooth radial annular partition of unity: with a fixed annular bump \(\psi\) such that \(\sum_{j\in\mathbb Z}\psi(2^{-j}\xi)=1\) for \(\xi\ne0\), put
\[
 k_\lambda=\mathcal F^{-1}(\psi e^{i\lambda\Phi}),\qquad
 k_j(x)=2^{jd}k_\lambda(2^j x).
\]
Then \(\sum_j k_j\) converges to \(K_\lambda\) distributionally by bounded convergence on the Fourier side. For each \(\lambda\), it converges in every \(C^m\) on compact sets off zero by the geometric low-frequency bound and the Schwartz upper bound at high frequencies. Distributional homogeneity therefore gives the displayed off-zero formula.

Choose \(a>0\) small enough that \(|v|\ge 2a\) on \(V\) and truncate \(h\) smoothly to \(h_\lambda\) supported in \(B(0,a\lambda)\), equal to \(h\) on \(B(0,a\lambda/2)\), with \(|h_\lambda|\le |h|\). Since \(h\) is Schwartz, the \(L^2\) norm of the difference is \(O(\lambda^{-N})\) for every \(N\). By Plancherel and Cauchy–Schwarz on \(\lambda V\), its contribution to (1) is \(O(\lambda^{d/2-N})\). For any \(y\) in the support of \(h_\lambda\), \(\lambda V-y\) lies in a radial annulus with radii \(a\lambda,C_V\lambda\). Integrating the absolute kernel over this annulus costs only \(\log(C_V/a)\|\Omega_\lambda\|_{L^1(S^{d-1})}\). Fubini off the support of \(h_\lambda\) and \(\|h_\lambda\|_1\le\|h\|_1\) show from (1) that
\[
 \|\Omega_\lambda\|_{L^1(S^{d-1})}\ \ge\ c_3\lambda^{d/2}\qquad(\lambda\ge\lambda_0). \tag{2}
\]
In particular, this argument does not require selecting one global branch of the angular Gauss map or ruling out interference between stationary points of the full kernel.

## 3. Far shells give the sharp \(p\)-dependence

First we need the angular integral of the full spatial gradient of the kernel. By Plancherel \(\|\nabla k_\lambda\|_2\le C_\psi\), independently of \(\lambda\). On the fixed shell \(A_1=\{1<|x|<2\}\), scaling and Cauchy–Schwarz give
\[
 \int_{A_1}|\nabla k_j(x)|\,dx
 \le C 2^{j(1+d/2)}.
\]
For \(|z|\ge C_\Phi(1+|\lambda|)\), the normalized phase \((z\cdot\xi+\lambda\Phi(\xi))/|z|\) is uniformly nonstationary on the annulus supporting \(\psi\), with all derivatives bounded there uniformly over such \(\lambda,z\). Integrating by parts any fixed number of times, with amplitude \(\xi\psi(\xi)\) for the spatial derivative, gives \(|\nabla k_\lambda(z)|\le C_N |z|^{-N}\). Thus the contribution from \(2^j>C_\Phi(1+|\lambda|)\) to the last integral is bounded by \(C_N 2^{j(1+d-N)}\). Sum the two estimates separately, using \(N>d+1\), and then homogeneity of the derivative to obtain
\[
 \int_{S^{d-1}}|\nabla K_\lambda(\theta)|\,d\theta
 \ \le\ C (1+|\lambda|)^{d/2+1}. \tag{3}
\]
Here the full ambient derivative restricted to the sphere is meant; the conversion from \(A_1\) multiplies its integral by the fixed radial factor \(\int_1^2 r^{-2}\,dr\).

Fix a nonnegative \(f\in C_c^\infty(B(0,1))\) with \(\int f=1\). For \(R\ge2\) let \(A_R=\{R<|x|<2R\}\). For \(x\in A_R\), \(T_\lambda f(x)=\int K_\lambda(x-y)f(y)\,dy\). The fundamental theorem of calculus, translation of the shell, and (3) give
\[
 \int_{A_R}|T_\lambda f(x)-K_\lambda(x)|\,dx
 \le \int_{\{R/2<|x|<3R\}}|\nabla K_\lambda(x)|\,dx
 \le C\,\lambda^{d/2+1}/R \qquad (\lambda\ge1).
\]
On the other hand \(\int_{A_R}|K_\lambda(x)|\,dx=(\log 2)\|\Omega_\lambda\|_1\). It follows from (2) that for \(R\ge B\lambda\) and \(\lambda\ge\lambda_0\), with \(B\) fixed large enough,
\[
 \int_{A_R}|T_\lambda f(x)|\,dx\ge c_4\lambda^{d/2}. \tag{4}
\]
Take the disjoint shells with \(R=2^j B\lambda,\ j\ge0\). For \(1<p\le2\), Hölder on each shell, and then their geometric sum, give
\[
 \|T_\lambda f\|_p^p\ \ge\ (c_4\lambda^{d/2})^p
 \sum_{j=0}^\infty |A_{2^j B\lambda}|^{1-p}
 =
 (c_4\lambda^{d/2})^p
 \frac{(\lvert A_1\rvert(B\lambda)^d)^{1-p}}
 {1-2^{-d(p-1)}}.
\]
The fixed volumes and \(\|f\|_p\) have bounded effects uniformly for \(1<p\le2\); also
\((1-2^{-d(p-1)})^{-1/p}\gtrsim_d(p-1)^{-1/p}\gtrsim(p-1)^{-1}\), since \(s^{s/(1+s)}\) is bounded below on \(0<s\le1\). This gives \(c(p-1)^{-1}\lambda^{d(1/p-1/2)}\), precisely \(c(p^*-1)\) times the claimed power. The duality \(T_\lambda^*=T_{-\lambda}\) gives the \(p>2\) bound with the same uniform dependence.

To include \(1\le|\lambda|\le\lambda_0\), the kernel on \(A_1\) is continuous in \(\lambda\) in \(C^1\) by the same low- and high-frequency convergence, now uniform on this compact parameter interval. The angular kernel is nonzero for every \(\lambda\ne0\): otherwise \(K_\lambda\) would be supported at zero and its Fourier transform would be a polynomial, hence a constant by boundedness. But \(e^{i\lambda\Phi}\) is not constant for real nonconstant \(\Phi\) on the connected sphere. Thus on the compact parameter interval \(\|\Omega_\lambda\|_1\) has a strictly positive minimum and the fixed-shell integral of the gradient is bounded uniformly. Redo (4) with a large fixed \(R_0\) and a positive constant on the right, obtaining \(\|T_\lambda\|_p\gtrsim(p^*-1)\); the omitted power of \(\lambda\) is bounded on the compact interval uniformly in \(p\). The same one-shell integral yields a weak lower bound on this compact interval by using a uniform pointwise upper bound on \(T_\lambda f\) there (the kernel is bounded on the translated compact shell, away from zero); thus a uniformly positive portion of that shell lies above a fixed positive threshold. This finishes the proof.

## 4. Exact comparison with the primary questions

* [Maz’ya 2018, Section 4.2, Problem 15](https://link.springer.com/content/pdf/10.1007/s00020-018-2460-8.pdf#page=11) proposed exponent \((d-1)|1/2-1/p|\). Its universal falsity is already known. [Dragičević–Petermichl–Volberg 2006, Section 1, Theorems 5–6](https://ddd.uab.cat/pub/prepub/2006/hdl_2072_3600/Pr690.pdf#page=5) already gave a near-sharp lower bound for the cosine phase in dimension two up to an arbitrarily small loss, enough to refute that particular bound. [Bulj–Kovač 2023, Theorems 2 and 3](https://arxiv.org/pdf/2203.04035#page=2) give the general sharp upper bound, sharp joint dependence for selected even-dimensional phases, and remove the cosine loss in dimension two. [Stolyarov, 2022 preprint](https://arxiv.org/abs/2203.04881) independently establishes the sharp power for a particular phase in every dimension, without claiming sharp dependence on \(p\).
* [Bulj, *Archiv der Mathematik* 123 (2024), 75–86](https://doi.org/10.1007/s00013-024-01994-y), Theorem 2, proves full-power growth for all nonconstant phases in \(d=2\) and for an open dense set in \(d\ge3\), for each fixed \(p\). The [author's Section 4, Remark 1](https://arxiv.org/pdf/2308.10582#page=8) asks whether, in \(d\ge3\), a nonconstant phase can have zero liminf after dividing by the full power. The answer here is no for every \(1<p<\infty\), with a uniformly positive lower constant even after dividing by \(p^*-1\). Remark 2 raises sharp dependence in both parameters beyond the planar treatment; the theorem gives this simultaneously for every nonconstant phase. The local stationary-phase criterion is classical and already used by Bulj; the new steps are the global no-everywhere-degenerate lemma and the angular-mass-to-far-shell lower bound.
* Targeted searches for the distinct all-nonconstant and joint-in-\(p\) scopes found the above primary prior and the explicit residual questions, not a matching later primary result. This is not a certificate of priority.

## Reviewed companion from the December campaign

Weaker alternate proof of all-phase multiplier theorem K0088; original universal refutation due to Bulj–Kovač. No separate placement. See [mazya-angular-oscillatory-multiplier-sharp-ambient-exponent](supporting/mazya-angular-oscillatory-multiplier-sharp-ambient-exponent.md).

## Reviewed companion from the December campaign

Same sharp joint norm result covered by stronger K0088; explicit Riesz leading kernel asymptotic retained as supporting proof only. See [riesz-group-joint-sharp-norms-all-dimensions](supporting/riesz-group-joint-sharp-norms-all-dimensions.md).
