# Reconstruction from distant planar illumination bodies

Research proof frozen 19 December 2026. **Scope.** This is the area-enclosed-by-tangents counterpart of Hammer's taut-string question in [Croft–Falconer–Guy A32, printed pp. 42–43](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html), not an assertion about a single level. The sublevel sets below are the classical [Werner illumination bodies](https://doi.org/10.4064/sm-110-3-257-269). This is not the translate-versus-translate hull function of [Horváth–Lángi 2022, §1](https://doi.org/10.1007/s10711-022-00673-y), whose projection/volume nonuniqueness result is for a different function; their paper distinguishes the point-illumination construction and the single-level homothety question. The planar even Rayleigh bound below is a consequence of the [Böröczky–Lutwak–Yang–Zhang log-Brunn–Minkowski inequality](https://doi.org/10.1016/j.aim.2012.07.015); we prove the odd exclusion at its threshold separately.

**Theorem.** For a full-dimensional compact convex \(K\subset\mathbb R^2\) put \(G_K(x)=|\operatorname{conv}(K\cup\{x\})|\) and \(I_K(t)=\{x:G_K(x)-|K|\le t\}\). The leading directional slope and direction-dependent constant term of \(G_K(r u)\) as \(r\to\infty\), in fixed coordinates, determine \(K\), even if the constant term is known only up to one additive constant independent of \(u\). In particular, if \(I_K(t_j)=I_L(t_j)\) for any sequence of common labeled excess parameters \(t_j\to\infty\), then \(K=L\). The same holds for contours labeled by the total area instead of the excess. Moreover, circular illumination bodies at arbitrarily large parameters, with possibly varying centers, force \(K\) to be a disk. These statements require no smoothness.

## 1. The directional data

Write \(h=h_K(\theta)\) and \(\rho=h''+h\) for the nonnegative planar length measure indexed by outer normals, with the second derivative in distributions. Denote \(n_\theta=(\cos\theta,\sin\theta)\). The area-of-visible-triangles formula is
\[
 G_K(x)=|K|+\tfrac12\int_{S^1}(x\cdot n_\theta-h(\theta))_+\,d\rho(\theta).
 \tag{1}
\]
For a polygon the added triangles with its visible sides as bases have disjoint interiors and fill the added hull. For a general convex body approximate by polygons: the supports converge uniformly, the nonnegative length measures converge weakly (from \(h''+h\) and their convergent total masses), and the area of convex hulls converges. Thus (1) holds including corners and flat faces.

For \(u=n_\alpha\), set \(M_K(\alpha)=\int_{\{u\cdot n_\theta>0\}}h(\theta)\,d\rho(\theta)\). At every direction for which its two perpendicular normals are not atoms of \(\rho\), (1) gives
\[
 G_K(r u)=\frac{r}{2}w_K(\alpha+\pi/2)+|K|-\frac12 M_K(\alpha)+o(1).
 \tag{2}
\]
Indeed, if \(c=u\cdot n_\theta\), the difference between \((rc-h)_+\) and \(r c_+-h\mathbf1_{\{c>0\}}\) is bounded by \(2\|h\|_\infty\) and vanishes off \(\{|c|\le\|h\|_\infty/r\}\), whether or not \(h\) is positive. Its integral tends to zero at the stated directions, which exclude at most countably many. The leading identity \(\int c_+\,d\rho=w_K(\alpha+\pi/2)\) is Cauchy projection, or follows because the kernel \(c_+\) satisfies \(c_+''+c_+=\delta_{\alpha-\pi/2}+\delta_{\alpha+\pi/2}\) in angular distributions. The leading term also has a globally uniform \(O_K(1)\) remainder by the Lipschitz bound for the positive part. Thus the limits available almost everywhere in (2) suffice even for bodies with facets.

From the slopes recover \(g=(h+h_\pi)/2\), where the subscript means the angular translate by \(\pi\). For two inputs with the same slopes and intercepts modulo a constant, their \(M\)'s differ by a constant almost everywhere. Differentiating a semicircle integral as a convolution of the measure \(h\,d\rho\) with the semicircle indicator gives the difference of the two perpendicular translates of that measure. Thus \(h_K\,d\rho_K-h_L\,d\rho_L\) is antipodally even. For \(h=g+f\) with \(f_\pi=-f\), its odd product measure, using the unnormalized difference of antipodes, is
\[
 h\,d\rho-(h\,d\rho)_\pi=2\,[\,g(f''+f\,d\theta)+ f\,d\rho_g\,],
 \quad \rho_g=g''+g\,d\theta .
\]
The two inputs' odd support difference \(\delta=f_K-f_L\) therefore obeys
\[
 g(\delta''+\delta\,d\theta)+\delta\,d\rho_g=0,\qquad
 \delta(\theta+\pi)=-\delta(\theta).
 \tag{3}
\]
All products are continuous functions times finite measures. With \(F=\delta/g\) (the centrally symmetric support \(g\) is strictly positive), the product rule for Lipschitz functions with BV derivatives gives
\[
 -(g^2 F')'=2 Fg\,d\rho_g.
 \tag{4}
\]

## 2. There is no odd eigenfunction at this threshold

For real \(\pi\)-periodic \(f\in H^1\) of weighted mean zero, \(\int f g\,d\rho_g=0\) on a period, the planar symmetric log-Brunn–Minkowski theorem implies
\[
 \int g^2(f')^2\,d\theta\ \ge\ 2\int f^2 g\,d\rho_g .
 \tag{5}
\]
For smooth positive-radius \(g\) and smooth periodic \(f\), apply log-concavity of area to the support path \(g e^{tf}\), a valid even support for sufficiently small \(|t|\). The first area derivative is \(\int f g\,d\rho_g=0\). Its second derivative, computed from \(|K_h|=\frac12\int(h^2-(h')^2)\), is \(2\int f^2 g\,d\rho_g-\int g^2(f')^2\). This proves (5) there. Smooth the angular support of a general \(g\) and add a vanishing positive constant, subtract each approximating weighted mean, then pass by uniform convergence and weak convergence of the length measures. Finally approximate \(f\) in \(H^1\) (which implies uniform convergence on a one-dimensional circle) with the same mean adjustment.

Suppose \(\delta\ne0\) in (3). Its zeros are simple crossings: its first derivative has bounded variation, any jump is proportional to the value \(\delta\), and unique continuation holds for the second-order equation with a finite-measure coefficient. Explicitly, with value and derivative zero at \(x_0\), integrating the equation twice bounds the supremum of \(|\delta|\) on a length-\(\varepsilon\) interval by that same supremum times \(\varepsilon\) times the total variation bound on the coefficient. Iterate for small \(\varepsilon\), in either direction. The same uniqueness applies to (4) with continuous positive \(g\), integrating the first-order system \(F'=W/g^2,\ dW=-2Fg\,d\rho_g\). At a zero the traces of the derivative agree, so a nonzero derivative ensures a genuine crossing and an isolated zero. Compactness makes the zero set finite on a period.

Choose a zero \(\theta_0\) and suppose \(\delta>0\) immediately to its right. It must have a zero inside \((\theta_0,\theta_0+\pi)\). Otherwise the Wronskian with \(y(\theta)=\sin(\theta-\theta_0)\), namely \(y\delta'-y'\delta\), starts and ends at zero but has derivative measure \(-y\delta\,d\rho_g/g\), nonpositive and strictly negative in total. Indeed \(\rho_g\) has positive mass inside the interval: if none, then \(g''+g=0\) there and its positive antipodally equal endpoint values would have opposite signs. This contradiction proves the intermediate zero. Because \(\delta\) is antiperiodic, its sign just left of \(\theta_0+\pi\) is the same as just right of \(\theta_0\). There are thus at least two interior crossings and at least three nodal intervals in the half-period.

Restrict \(F\) to two of those nodal intervals, extending each restriction by zero outside its own interval in that half-period and periodically across its ends. They are periodic \(H^1\) functions. Testing (4) with each restriction on its original interval gives exact Rayleigh quotient 2. Each has nonzero weighted mean before sign adjustment, since it is of fixed sign in its interval and zero weight there would contradict its positive Dirichlet energy. A nonzero combination of the two has weighted mean zero and still has quotient 2, by the disjoint interiors. It attains equality in (5), so polarization against all mean-zero periodic tests, and then against constants by the mean-zero property, makes it a weak solution of (4). It vanishes on the open unused third nodal interval, contradicting the same elementary uniqueness. Therefore \(\delta=0\) in (3), proving recovery.

## 3. Consequences for far contours

The leading approximation in (2) with the uniform bounded remainder guarantees that the radial points of \(I_K(t_j)\) go to infinity in every direction (for all large \(j\) the bodies contain the coordinate origin). If the two labeled contours agree, take their common radial point in each direction and apply (2) along its radii. First the slopes agree; then the intercepts agree up to the single offset if total instead of excess areas were used. This is the asserted inverse result. Equivalently a direction-independent offset is harmless throughout the proof in §1.

Finally, if \(I_K(t_j)\) are disks, dividing their radial functions by \(t_j\) gives the uniform limit \(2/w_K(\alpha+\pi/2)\), a positive antipodally even radial function. The limiting body is itself a disk (centers and radii on that scale are bounded, and pass to a subsequence), therefore centered at zero. Thus \(K\) has constant width \(w\). The unscaled disks now lie between centered disks of radii \(2t_j/w\pm O_K(1)\), so their centers are bounded and their radii differ from \(2t_j/w\) by bounded amounts. Pass to a subsequence with center tending to \(c\) and radius correction tending to a scalar \(c_0\). Their radial functions are \(2t_j/w+c_0+c\cdot n_\alpha+o(1)\). Formula (2), after subtracting \(|K|\), gives \(M_K(\alpha)=w(c_0+c\cdot n_\alpha)\) almost everywhere. For the disk \(L\) of width \(w\) centered at \(c\), the semicircle integral is \(M_L(\alpha)=|L|+w c\cdot n_\alpha\), because \(d\rho_L=(w/2)d\theta\). The directional data of \(K,L\) therefore agree modulo a constant as in the theorem, so \(K=L\). No corresponding one-level assertion is needed.