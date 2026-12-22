# Hammer's taut string: sharp far-field geometry and constant-width rigidity

Research proof frozen 19 December 2026. **Original scope.** Croft–Falconer–Guy [*Unsolved Problems in Geometry*, A32, printed pp. 42–43](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html) attribute to Hammer the question of what conditions on the outer taut-string curve force its inner body to be a disk or constant width, and explicitly ask for a formulation of roundness for long strings. The related standard string construction and excess parameter are classical (e.g. [Gutkin–Katok 1995, §1.3](https://doi.org/10.1007/BF02100183)). [Gutkin 2012, Theorems 1–2 and Corollary 3](https://link.springer.com/content/pdf/10.1007/s00021-011-0071-0.pdf) obtains the trigonometric resonance used below when **constant incidence is prescribed**; we do not claim new priority for that equation or the associated smooth fixed-angle families. Here both widths being constant forces that incidence condition, and the long-string width/roundness expansion does not require either width to be constant. The single-level circular and constant-width alternatives from A32 are distinguished in §5.

Let \(K\subset\mathbb R^2\) be a convex body, with support function \(h(\theta)\), perimeter \(P\), and diameter \(d\). Write \(C_s\) for the convex body enclosed by the taut string of total length \(s>P\). The normal \(n_\theta=(\cos\theta,\sin\theta)\) and its positive right-angle rotation \(J n_\theta\) give the directional widths \(w_K(\theta)=h(\theta)+h(\theta+\pi)\).

**Results.** Put \(R=(s-P/2)/2\) and
\[
 a(\theta)=\tfrac12\left(\int_{\theta-\pi/2}^{\theta+\pi/2}h(t)\,dt-P/2\right).
\]
For \(R\gg d\), after placing the origin in \(K\), uniformly in \(\theta\),
\[
 h_{C_s}(\theta)=R+a(\theta)-\frac{w_K(\theta+\pi/2)^2}{8R}+O(d^3/R^2).
 \tag{1}
\]
Here \(a\) is antipodally odd, and \(2a'(\theta)=h(\theta+\pi/2)-h(\theta-\pi/2)\). Hence the full labeled far-string family determines \(K\), and its width function determines the inner width. The best circle approximation has a nonzero limiting absolute error for a noncentrally-symmetric \(K\), but order \(R^{-1}\) for a centrally symmetric nondisk, with the exact leading coefficient below.

Arbitrarily large constant-width outer string curves force a disk. If the inner body is itself of constant width but is not a disk, it has only finitely many constant-width string levels. More precisely, if \(K\) has constant width \(w\), put \(f=h-w/2\) and let \(\beta_0\in(0,\pi/2)\) be the unique solution of \(s-P=w(\tan\beta_0-\beta_0)\). Then
\[
 C_s\text{ is constant-width}\quad\Longleftrightarrow\quad
 \tan(k\beta_0)=k\tan\beta_0
 \ \text{for every odd }k\ge3\text{ with }\widehat f(k)\ne0.
 \tag{2}
\]
In this case its constant width is \(w/\cos\beta_0\), and the angle from its normal to each of the two tangent normals of \(K\) is exactly \(\beta_0\). There are smooth analytic nondisks with arbitrarily many exceptional finite string levels. For a fixed constant-width nondisk, the far-string width oscillation is of order \(R^{-3}\), with the coefficient in (8). At a single level, a circular outer curve does force a concentric inner disk; a real-analytic, positively curved constant-width outer curve does **not** force the inner body to be constant-width. See §5.

## 1. An envelope formula, without smoothness of the inner boundary

For an external point \(x\), the taut string consists of the two tangent segments and the intervening boundary of their convex hull with \(K\). Thus \(C_s=\{x:P(\operatorname{conv}(K\cup\{x\}))\le s\}\). By the planar Cauchy perimeter formula its excess over \(P\) is
\[
 S(x)=\int_0^{2\pi} (x\cdot n_t-h(t))_+\,dt.
\]
It is convex, and grows unboundedly uniformly at infinity. For \(x\notin K\) the strict active set is the open interval of normals strictly separating \(x\) from \(K\), of length \(2\beta\in(0,\pi)\) (the two endpoints are tangent normals; an inner disk about the origin bounds the interval strictly inside a semicircle). Dominated differentiation gives \(\nabla S(x)=2\sin\beta\, n_\theta\), with \(\theta\) its midpoint, since only the two endpoints have equality. The outer levels at excess \(\tau=s-P>0\) therefore have a nonzero continuous gradient. They are strictly convex: if a nontrivial support segment on one level existed, equality in convexity of the integral of positive parts would make its two endpoints have identical open active arcs. Both would then lie on the two nonparallel tangent lines at that arc's endpoints, which forces the points identical.

For any trial centered interval \((\theta-\beta,\theta+\beta)\), integrating the affine expression without the positive part over just that interval gives a lower bound for \(S(x)\). At the support point of \(C_s\) with outer normal \(n_\theta\), its actual active interval achieves equality. Thus, writing
\[
 I(\theta,\beta)=\int_{-\beta}^{\beta}h(\theta+t)\,dt,\qquad
 H_\tau(\theta)=h_{C_{P+\tau}}(\theta),
\]
we have the exact envelope
\[
 H_\tau(\theta)=\min_{0<\beta<\pi/2}
 \frac{\tau+I(\theta,\beta)}{2\sin\beta}.
 \tag{3}
\]
The only minimizer is the actual half-angle, because equality in the positive-part bound forces the two open intervals to agree. At either the actual minimum or any stationary angle the equation is
\[
 T_h(\theta,\beta):=\tan\beta\,\big(h(\theta+\beta)+h(\theta-\beta)\big)-I(\theta,\beta)=\tau.
 \tag{4}
\]
In fact any stationary angle gives the global minimum. Extend \(h\) homogeneously and write \(m(\beta)=\frac12(h(n_\theta+\tan\beta\,Jn_\theta)+h(n_\theta-\tan\beta\,Jn_\theta))\), nondecreasing in \(\beta\) by even convexity in \(\tan\beta\). Then \(T_h=2\sin\beta\,m-I\) has derivative \(2\sin\beta\,m'\ge0\) almost everywhere, since \(I'=2\cos\beta\,m\). All functions are locally absolutely continuous. The derivative of the objective of (3) has exactly the sign of \(T_h-\tau\), as desired.

For later use the support derivative in \(\tau\) is \(1/(2\sin\beta)\). Indeed the convex first-order inequality for \(S\) between two support points with fixed normal \(n_\theta\) squeezes the support difference quotient between the reciprocal gradient lengths at the two points. The support points vary continuously in \(\tau\), by their uniqueness and Hausdorff continuity of the sublevel sets (use convex interpolation with an interior point). This proves the claimed derivative even for a nonsmooth \(K\).

## 2. Uniform long-string expansion and best circle

Set \(x=\pi/2-\beta\) at the actual minimizer. From (4), \(\tau\le 2d\tan\beta\), so \(x=O(d/R)\) for \(R\gg d\); here \(0\le h\le d\), \(P\le2\pi d\). Set \(q=w_K(\theta+\pi/2)\). The support function is \(d\)-Lipschitz in angle, hence \(I(\theta,\pi/2-x)=I(\theta,\pi/2)-q x+O(d x^2)\). For \(x=O(d/R)\), the objective in (3) is
\[
 R+a(\theta)-\tfrac12 q x+\tfrac12 R x^2+O(d^3/R^2),
\]
uniformly. The quadratic attains its minimum at \(x=q/(2R)>0\), within the same range, so completing the square and using this trial angle prove (1). The parity and derivative of \(a\) follow directly by integrating the support function across a semicircle. In particular
\[
 w_{C_s}(\theta)=2R-\frac{w_K(\theta+\pi/2)^2}{4R}+O(d^3/R^2).
 \tag{5}
\]
For reconstruction, the angular support mean determines \(P\) from \(P=2\lim_{s\to\infty}(s-2\,\mathrm{mean}(h_{C_s}))\). Then (1) identifies \(a\) and (5) identifies \(w_K\) (positive square root). The derivative of \(a\) gives the difference \(h(\theta+\pi/2)-h(\theta-\pi/2)\), recovering both individual supports. This uses labeled positions and string lengths; no unlabeled-data claim is made.

Precisely, let \(E_s=\inf_{c,r} d_H(C_s,c+rB_2)\). The support norm and (1) give \(E_s=\inf_c\|a-c\cdot n_\theta\|_\infty+O_K(R^{-1})\), since a constant added to an odd function cannot decrease its supremum norm. The limiting error vanishes exactly when \(a\) is linear, or equivalently when the odd part of \(h\) is linear (differentiate \(a\)); this is exactly central symmetry up to translation. If \(K\) is centered symmetric, \(C_s\) is centered symmetric, so a translating center cannot help, and (1) gives
\[
 E_s=\frac{\max w_K^2-\min w_K^2}{16R}+O_K(R^{-2}).
\]
The coefficient is positive for every centered symmetric nondisk.

## 3. Exact paired-width comparison and the resonance set

Now \(h=w/2+f\) with \(f(\theta+\pi)=-f(\theta)\). The sum of the two objectives in (3) at \(\theta,\theta+\pi\), evaluated at any common \(\beta\), is \((\tau+w\beta)/\sin\beta\). At the disk's minimizing angle \(\beta_0\) in (2), this gives
\[
 w_{C_s}(\theta)\le w/\cos\beta_0
 \tag{6}
\]
for every \(\theta\). The disk equation has a unique positive solution since \(\tan\beta-\beta\) increases strictly from zero to infinity. The stationary residual for the first objective at this angle is
\[
 B(\theta)=\tan\beta_0\,[f(\theta+\beta_0)+f(\theta-\beta_0)]
           -\int_{-\beta_0}^{\beta_0} f(\theta+t)\,dt.
 \tag{7}
\]
It is continuous and antipodally odd, so it vanishes somewhere. In those directions both objectives are stationary at \(\beta_0\), hence both are minimized there by (4). Thus the bound (6) is attained at some direction. Constant width of \(C_s\) is therefore equivalent to equality in (6) at every direction, i.e. to \(B\equiv0\), since equality requires \(\beta_0\) to minimize both objectives. The Fourier multiplier of (7) at odd \(k\) is \(2(\tan\beta_0\cos k\beta_0-\sin k\beta_0/k)\). For \(k=1\) it vanishes identically; for \(k\ge3\) its vanishing is exactly (2) (it is nonzero if \(\cos k\beta_0=0\)). The actual tangent-normal half-angle is then the same \(\beta_0\) at every direction by uniqueness in (3).

If \(K\) is a constant-width nondisk, one of these \(k\ge3\) modes is active, and that nonzero trigonometric polynomial has only finitely many roots, including at the endpoints. Hence the exceptional string parameters are precisely the finite common resonance set. There are examples with unbounded numbers of *finite* exceptional parameters: take \(h=w/2+\epsilon\cos k\theta\) for odd \(k\) with \(0<|\epsilon|<w/[2(k^2-1)]\). This is an analytic support function with positive curvature radius. For \(k=2m+1\), every interval \((j\pi/k,(j+1/2)\pi/k)\), \(1\le j\le m-1\), contains a root of (2) by the opposite signs of \(\tan(k\beta)-k\tan\beta\) at its ends. The outer at each such level is noncircular too, as the active Fourier multiplier in \(I(\theta,\beta_0)/(2\sin\beta_0)\) is nonzero.

If \(K\) instead has nonconstant width, (5) separates two fixed directions for all large \(s\). In particular no nonconstant-width \(K\) can have an unbounded sequence of constant-width string levels. More generally the set of exact exceptional levels in an intermediate compact range for a nonconstant-width \(K\) is not addressed here.

## 4. Sharp cubic width defect for a constant-width inner nondisk

A planar constant-width support is \(C^{1,1}\): its curvature-radius distribution \(h''+h\) is nonnegative, and adding its antipodal translate gives the measure \(w\,d\theta\), so it has bounded density. Write \(\rho=s-P/2=2R\), \(x_\pm=\pi/2-\beta_\pm\) at the two antipodal supporting directions, and \(t=\theta+\pi/2\). Since \(P=\pi w\) by integrating \(h+h_\pi=w\), equation (4) reads
\[
 \rho=w(\cot x_\pm+x_\pm)\pm b_\theta(x_\pm),\qquad
 b_\theta(x)=\cot x\,[f(t-x)-f(t+x)]-\int_{-(\pi/2-x)}^{\pi/2-x}f(\theta+y)\,dy.
\]
The functions \(b_\theta\) are uniformly Lipschitz near zero: the difference quotient of \(f\) is the interval average of its Lipschitz derivative and \(x\cot x\) is smooth. Let
\[
 b_0(\theta)=-2 f'(\theta+\pi/2)-\int_{-\pi/2}^{\pi/2}f(\theta+y)\,dy .
\]
This is continuous and odd under the antipodal shift. In particular \(x_\pm=O(\rho^{-1})\) and \(x_+-x_-=O(\rho^{-2})\) by the derivative of \(\cot x+x\). Thus \(b_\theta(x_\pm)=b_0+O(\rho^{-1})\) and their difference is \(O(\rho^{-2})\).

To display the expansion, put \(q_\pm=\rho\mp b_\theta(x_\pm)\). Inverting \(q/w=\cot x+x=x^{-1}+(2/3)x+O(x^3)\) gives \(x_\pm=w/q_\pm+(2/3)w^3/q_\pm^3+O(\rho^{-5})\). Consequently
\[
 x_+^2+x_-^2={2w^2\over \rho^2}+{6w^2 b_0^2+(8/3)w^4\over\rho^4}+O_K(\rho^{-5}),
 \qquad
 x_+^4+x_-^4={2w^4\over\rho^4}+O_K(\rho^{-5}).
\]
The linear contributions of the two \(b_\theta(x_\pm)\) differ by \(O(\rho^{-2})\), which is why the stated remainders hold without a second continuous derivative of \(h\). Using the support derivative from §1, the width derivative is \((2\cos x_+)^{-1}+(2\cos x_-)^{-1}\). Expanding it and integrating from infinity, where \(w_{C_s}(\theta)-\rho\to0\) by (5), gives
\[
 w_{C_s}(\theta)=\rho-\frac{w^2}{2\rho}
 -\frac{\frac12 w^2 b_0(\theta)^2+7w^4/24}{\rho^3}+O_K(\rho^{-4}).
 \tag{8}
\]
At odd Fourier frequency \(k\), the multiplier for \(b_0\) is \(2(k-1/k)\sin(k\pi/2)\); hence \(b_0\equiv0\) exactly for the disk up to translation. Otherwise \(b_0\) vanishes somewhere by its oddness and its square has positive oscillation. Thus the exact leading width oscillation at constant noncircular inner width is \(w^2\|b_0\|_\infty^2/(2\rho^3)\). In combination with (5), this certifies far-string disk rigidity also by two different sharp scales.

## 5. What can one tell from a single outer string curve?

**If the outer curve is a circle, the inner body is a concentric disk.** Center the circle at the origin and write its radius \(r\). At \(x=r n_\theta\) the two supporting normals of \(K\) through \(x\) are the endpoints of its active arc, so their angles are \(\theta\pm\beta(\theta)\). The angle function is continuous: the magnitude of the continuous outer gradient in §1 is \(2\sin\beta(\theta)\), with \(0<\beta<\pi/2\). The forward supporting chord with normal of angle \(\theta+\beta(\theta)\) reaches the same circle at angle \(\theta+2\beta(\theta)\). At that next point it is still a supporting line to \(K\), now the negative-angle endpoint of its active arc. It follows that
\[
 \beta(\theta+2\beta(\theta))=\beta(\theta).
\]
If \(\beta\) were nonconstant, its interval of values would contain a value irrational relative to \(\pi\). Its forward orbit is then dense on the circle, forcing \(\beta\) constant by continuity. The support equation at \(x\) gives \(h_K(\theta+\beta)=r\cos\beta\) for every \(\theta\). Thus \(K\) is the disk of radius \(r\cos\beta\) with the same center. This is the standard circle-billiard invariant-graph argument in the tangent-normal coordinates of §1, and is included for contrast.

**A single constant-width outer curve is not enough.** Let the outer support be \(g(\theta)=r+\epsilon\cos(3\theta)\) with \(0<|\epsilon|<r/8\). It is real analytic with curvature radius \(r-8\epsilon\cos(3\theta)>0\) and constant width \(2r\). [Lazutkin 1973, definition of caustic, (0.1) and Theorem 1](https://www.mathnet.ru/links/c40d3ede5b40ac140170ea0497c05642/im2221_eng.pdf#page=1) gives closed convex caustics of any prescribed finite differentiability arbitrarily close to such an analytic positive-curvature billiard boundary. Take the domain \(K\) enclosed by one of them. The original paper's (0.1) is the constant string-excess identity; equivalently [Gutkin–Katok, §1.3](https://doi.org/10.1007/BF02100183) gives that this outer table is the string of fixed length about \(K\). Indeed the sum of the two tangent lengths minus the replaced caustic arc is exactly \(P(\operatorname{conv}(K\cup\{x\}))-P(K)\); it is constant on the table. The entire table is therefore that level, not just a subset of a level, for instance by the strict radial monotonicity of the excess outside \(K\).

If \(K\) also had constant width, §3 would force a common half-angle \(\beta_0\) and hence \(g(\theta)=(\tau+I(\theta,\beta_0))/(2\sin\beta_0)\). The nonzero third Fourier mode of \(g\) would require a nonzero third mode of \(h_K\), and then (2) would give \(\tan(3\beta_0)=3\tan\beta_0\). There is no solution in \(0<\beta_0<\pi/2\): in sine-cosine form the residual \(\sin(3\beta_0)\cos\beta_0-3\cos(3\beta_0)\sin\beta_0=8\sin^3\beta_0\cos\beta_0\) is strictly positive. Thus every such convex near-boundary caustic of this outer table fails constant width. In particular these counterexamples occur for smooth outer curves arbitrarily close to circles and with inner boundaries of any prescribed finite differentiability. The imported results here are the classical circular billiard dynamics and existence/string reconstruction of caustics; the new obstruction for the example is the simultaneous constant-width implication (2).