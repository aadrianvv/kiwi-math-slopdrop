> **ID:** `R204` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2001
> **Target / Source:** [Schneider (2001), p. 264](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.42/no.1/b42h1rsc.pdf#page=2) · [AIM, Problem 10, p. 3](https://aimath.org/WWN/fourierconvex/fourierconvex.pdf#page=3)
> **Verification Status:** ⬜ No Lean verification or computational proof
> **Scope & Prior-Work Credit:** Openness and examples near Euclidean space were known. The result here is density at every origin-symmetric convex body in dimension at least three. It concerns positive Crofton measures only.
> **Epistemic Status:** Proposed AI-assisted proof, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED (AI full read) · [report](../../../review/reports/r204.md)

---

# Generic failure of positive Crofton measures for Busemann hypersurface area

## Result and provenance

Write $`\mathcal K_s^n`$ for the space of origin-symmetric compact convex bodies with nonempty interior in $`\mathbb R^n`$, with the Hausdorff metric. For a body $`L`$ containing zero in its interior let $`h_L`$ be its support function, $`\rho_L`$ its radial function and $`L^\circ`$ its polar. A centered zonoid is a Hausdorff limit of sums of centered segments. The intersection body is defined by $`\rho_{IK}(v)=\operatorname{vol}_{n-1}(K\cap v^\perp)`$ for unit $`v`$.

**Theorem.** For every $`n\ge3`$ the set

```math
 \{K\in\mathcal K_s^n:\ IK\text{ is not the polar of a zonoid}\}
```

is **open and dense**. It contains a dense subset of bodies with smooth boundary and strictly positive curvature. In particular, in the Baire category sense the stated property holds for most $`K`$.

Schneider explicitly posed the density problem in [*On the Busemann Area in Minkowski Spaces* (2001), p. 264](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.42/no.1/b42h1rsc.pdf#page=2), noting that openness was known. It appears in intersection-body form as [Schneider’s Problem 10 at the AIM workshop *Fourier analytic methods in convex geometry*, p. 3](https://aimath.org/WWN/fourierconvex/fourierconvex.pdf#page=3). [Alfonseca (2013), p. 2](https://arxiv.org/pdf/1303.3813v1#page=2) traces the conjecture back to Schneider and Wieacker (1997).

By [Schneider, Theorem 5.1 and (29), p. 18](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=18), this is equivalent to generic failure of a **positive** Crofton measure for Busemann $`(n-1)`$-area. Such a measure represents the area by integrating intersection counts over affine lines. Existence is equivalent to the polar intersection body $`(IK)^\circ`$ being a zonoid. See also the [positive-measure density conjecture, p. 21](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=21) and [Oberwolfach Report 04/2010, p. 152](https://ems.press/content/serial-article-files/46262#page=12). No claim is made here about existence or nonexistence of signed representations for general bodies.

[Schneider’s Theorem 5.4](https://home.mathematik.uni-freiburg.de/rschnei/Wuhan.pdf#page=20) gives examples close to a Euclidean ball. [Alfonseca](https://arxiv.org/pdf/1303.3813v1#page=3) gives sufficient conditions for bodies of revolution in dimensions four and six. Neither result establishes density at arbitrary bodies. The argument below places a small, smooth perturbation at a point selected by an integral inequality. The topology is Hausdorff, not a topology controlling high derivatives.

The dimensional qualification matters: in dimension two $`IK`$ is a rotated copy of $`2K`$, and every origin-symmetric planar convex body is a zonoid (approximate by symmetric polygons, each a zonotope). Hence in that dimension the displayed set is empty.

## 1. Normalizations

Put $`m=n-1\ge2`$ and let $`\sigma`$ be probability surface measure on $`S^m`$. Use the equatorial mean $`R`$ and the normalized cosine transform $`C`$:

```math
 R f(v)=\frac1{|S^{m-1}|}\int_{S^m\cap v^\perp}f(u)\,du,\qquad
 C f(v)=\frac{\int_{S^m}|v\cdot u|f(u)\,d\sigma(u)}
 {\int_{S^m}|v\cdot u|\,d\sigma(u)}.
```

Both preserve constants and integrals. On smooth even functions,

```math
 (\Delta_S+m)C=mR,\qquad
 C^{-1}H=\frac1m(\Delta_S+m)R^{-1}H .
\tag{1}
```

Here $`\Delta_S`$ has nonpositive eigenvalues. The first identity follows distributionally from $`(\Delta_S+m)|v\cdot u|=2\delta(v\cdot u)`$, with the normalization fixed by constants. To recall invertibility, by the Funk–Hecke formula the degree-$`2j`$ multiplier of $`R`$ is the normalized Gegenbauer polynomial evaluated at zero, namely

```math
 (-1)^j\prod_{i=1}^j \frac{2i-1}{m+2i-2}.
```

It is nonzero and its reciprocal has polynomial growth by the gamma ratio formula. The same properties for $`C`$ follow from (1), since $`m-\ell(\ell+m-1)\ne0`$ on even degrees. Thus both maps act bijectively on smooth even functions and are injective on even distributions. In particular a smooth even $`H`$ is a zonoid support function exactly when $`g=C^{-1}H\ge0`$. Indeed zonoid support functions are cosine transforms of finite positive even measures, with uniqueness by this injectivity; equivalently approximate measures by atoms for one direction, and use bounded mass by integrating support functions and pass to a weak limit for the other.

Write $`h=h_{K^\circ}=1/\rho_K`$ and

```math
 H=\frac1{R(h^{-m})}.
\tag{2}
```

By polar integration $`\rho_{IK}=\omega_m R(h^{-m})`$, where $`\omega_m`$ is the volume of the Euclidean unit $`m`$-ball. Hence $`IK`$ is the polar of a zonoid exactly when $`H`$ is a zonoid support function, the factor $`\omega_m`$ being immaterial. More precisely $`H=\omega_m h_{(IK)^\circ}`$ by polarity (convexity of $`IK`$ is Busemann’s theorem). If $`C\mu=H`$ for a finite positive even measure with the normalization above, then the directional measure in Schneider’s (29) for Busemann area is $`\mu/b_n`$, where $`b_n=\int |v_1|\,d\sigma(v)`$. This property is closed: Hausdorff convergence to a body with interior gives uniform convergence of the gauges, hence of (2), and zonoid support functions are closed under uniform limits.

It suffices for density to start from a smooth $`h`$ with

```math
 A=\nabla_S^2 h+hI>0
```

on the tangent spaces. Such support functions are dense by rotational smoothing of $`h`$ and addition of a small positive constant, followed by polarity. Suppose $`H`$ is a zonoid support function, since otherwise there is nothing to prove. Put the symmetric body with support $`H`$ in John's position, so its maximal-volume inscribed ellipsoid is the unit ball. This is allowed because $`I(TK)=|\det T|T^{-t}IK`$ by hyperplane volume change, so the body with support (2) transforms by $`|\det T|^{-1}T`$. For $`n>1`$ any invertible map can be written in this latter form by adjusting its scalar. Positive curvature of $`h`$ is preserved under invertible linear changes. This covariance also gives the Banach–Mazur formulation of the theorem. The property is invariant on linear isometry classes; Hausdorff convergence to a body with interior implies convergence of the classes, and conversely a convergent sequence of classes has linearly chosen representatives between arbitrarily close homothets of the limit body. Thus both openness and density pass to these classes.

## 2. Selecting the point

In these coordinates $`\min H=1`$. Put $`g=C^{-1}H`$. We claim that

```math
 \int g\,d\sigma=\int H\,d\sigma
 <\int h^{-m-1}\operatorname{tr}A\,d\sigma .
\tag{3}
```

In fact let $`u_i`$ be John's contact directions, with $`I=\sum_i a_i u_i u_i^t`$, $`a_i>0`$, $`\sum_i a_i=n`$. The body is contained in the slabs $`|x\cdot u_i|\le1`$, so

```math
 H(v)\le\sum_i a_i|v\cdot u_i|,\qquad
 \int H\,d\sigma\le n b_n,\quad
 b_n=\int |v_1|\,d\sigma(v)
 =\frac{\Gamma(n/2)}{\sqrt\pi\,\Gamma((n+1)/2)} .
```

On the other hand integration by parts gives

```math
\begin{aligned}
 \int h^{-m-1}\operatorname{tr}A\,d\sigma
 &=m\int h^{-m}\,d\sigma+(m+1)\int h^{-m-2}|\nabla_S h|^2\,d\sigma\\
 &\ge m\int H^{-1}\,d\sigma\ge\frac{m}{\int H\,d\sigma}.
\end{aligned}
\tag{4}
```

For $`n\ge4`$ we have $`(n b_n)^2<n-1`$: this follows in dimensions four and five from $`b_4=4/(3\pi)`$ and $`b_5=3/8`$ and in higher dimensions since $`b_{n+2}/b_n=n/(n+1)`$ and $`(n+2)^2(n-1)<(n+1)^3`$. This proves (3) there.

For $`n=3`$ we have $`\int H\,d\sigma\le3/2`$. Write $`\rho=h^{-1}`$ and choose $`e`$ with $`H(e)=1`$. On the upper hemisphere take $`z=v\cdot e\in[0,1]`$ and let $`s(z)`$ be the square root of the mean of $`\rho^2`$ along that latitude. Thus $`s(0)=1`$ by (2), and

```math
 t^2:=\int\rho^2\,d\sigma=\int_0^1 s^2\,dz,\qquad
 E:=\int|\nabla_S\rho|^2\,d\sigma\ge\int_0^1(1-z^2)|s'|^2\,dz .
```

Here $`z`$ is uniform on the upper hemisphere, evenness gives the full-sphere integrals, and differentiation of a norm is bounded by the norm of the derivative. The factor $`1-z^2`$ comes from the spherical metric. Applying Cauchy–Schwarz gives

```math
 1-t\le 1-\int_0^1 s\,dz=-\int_0^1(1-z)s'\,dz
 \le \sqrt{(2\log 2-1)E}.
```

The integration by parts can first be done short of the pole and then passed to the limit by boundedness and the energy estimate. Since $`t^2=\int H^{-1}\,d\sigma\le1`$, the right side of the identity in (4) is

```math
 2t^2+3E\ge 2t^2+\frac{3(1-t)^2}{2\log 2-1}
 \ge \frac6{3+2(2\log 2-1)}>\frac32 .
```

This proves (3) in every required dimension.

Choose a point $`p`$ and a number $`0<\beta<1`$ with

```math
 g(p)<\beta h(p)^{-m-1}\operatorname{tr}A(p).
\tag{5}
```

We now perturb $`h`$ inside two shrinking caps about $`\pm p`$. The point of the next computation is to control the response at $`p`$ of the **inverse** cosine transform, which is not a local operator.

## 3. Equatorial coordinates and inversion at a pole

Rotate so $`p=(1,0,\ldots,0)`$ and set

```math
 U(y)=\frac{(1,y)}{\sqrt{1+|y|^2}},\quad y\in\mathbb R^m,\qquad
 V(s,\theta)=\frac{(-s,\theta)}{\sqrt{1+s^2}},\quad \theta\in S^{m-1}.
```

Use the Euclidean hyperplane transform

```math
 \mathcal R F(s,\theta)=\int_{y\cdot\theta=s}F(y)\,d\mathcal H^{m-1}(y)
```

and Fourier convention $`\widehat F(\xi)=\int e^{-i y\cdot\xi}F(y)\,dy`$. If $`f`$ is smooth even, write

```math
 F(y)=(1+|y|^2)^{-m/2}f(U(y)),\qquad \kappa_m=2/|S^{m-1}|.
```

Then

```math
 (R f)(V(s,\theta))=\kappa_m \sqrt{1+s^2}\,\mathcal R F(s,\theta).
\tag{6}
```

Indeed use twice the hemisphere, its area factor $`(1+|y|^2)^{-(m+1)/2}`$ and the delta function of $`(y\cdot\theta-s)/\sqrt{(1+s^2)(1+|y|^2)}`$. This is just the coarea formula; the spherical gradient of the defining linear functional has length one on the equator.

For smooth even $`J`$ vanishing near the poles $`\pm p`$, set

```math
 B(s,\theta)=\frac{J(V(s,\theta))}{\kappa_m\sqrt{1+s^2}} .
```

It is smooth and compactly supported in $`s`$, uniformly in $`\theta`$. We obtain from (1) the formula

```math
 (C^{-1}J)(p)
 =\frac1{m(2\pi)^m}\int_{S^{m-1}}\int_0^\infty
 [m(m+1)-\tau^2]\widehat B(\tau,\theta)\tau^{m-1}\,d\tau\,d\theta ,
\tag{7}
```

where the hat acts only in $`s`$, and $`d\theta`$ is ordinary area.

For justification take $`f=R^{-1}J`$, so $`B=\mathcal R F`$. The Fourier slice formula gives $`\widehat F(\tau\theta)=\widehat B(\tau,\theta)`$ off zero. To address the borderline decay of $`F`$, note $`F=O((1+|y|)^{-m})`$ and $`\nabla F=O((1+|y|)^{-m-1})`$. Apply Fubini to $`\theta\cdot\nabla F`$, which is integrable and whose transform on the line is $`i\tau\widehat B`$ by differentiating the slice integral. In distribution terms the transforms of the coordinate derivatives represent $`i\xi_j\widehat F`$ by continuous functions, so the stated formula holds away from zero. The function $`\widehat B(|\xi|,\xi/|\xi|)`$ is bounded near zero and rapidly decreasing at infinity. Its inverse transform and $`F`$ both tend to zero at infinity; their difference is a polynomial by distributional support at the origin on the Fourier side, hence zero. Finally at $`y=0`$ the chart metric is Euclidean to first order, giving

```math
 (\Delta_S+m)f(p)=\Delta F(0)+m(m+1)F(0).
```

Fourier inversion yields (7).

## 4. A Fourier-positive curvature perturbation

Take a real even $`\phi\in C_c^\infty(\mathbb R^m)`$ such that

```math
 \widehat\phi\ge0,\qquad
 D^2\phi(0)=-\beta A(p),\qquad
 D^2\phi(y)\succeq -\beta A(p)\quad\text{for all }y .
\tag{8}
```

Indeed the autocorrelation of a nonzero real radial smooth compactly supported bump has nonnegative Fourier transform and Hessian at zero a strictly negative multiple of the identity, by integration by parts. An invertible linear change gives the desired negative matrix. The final inequality follows by Fourier inversion since $`1-\cos(y\cdot\xi)\ge0`$.

Write $`\widetilde h(y)=\sqrt{1+|y|^2}\,h(U(y))`$, the homogeneous support function evaluated at $`(1,y)`$. Define a smooth even $`h_\epsilon`$ by

```math
 \widetilde h_\epsilon(y)=\widetilde h(y)+\epsilon^2\phi(y/\epsilon)
\tag{9}
```

on the hemisphere and extend by symmetry. It equals $`h`$ near the equator and converges uniformly to $`h`$. Since $`D^2\widetilde h(0)=A(p)>0`$, on the perturbation region $`D^2\widetilde h_\epsilon\succeq (1-\beta)A(p)+o(1)>0`$ for small $`\epsilon`$. The positive-definiteness of this chart Hessian is precisely positivity of the tangential Hessian of the homogeneous extension, because the radial vector is in its kernel and the chart affine hyperplane is transverse. Thus $`h_\epsilon`$ is again a support function of positive curvature, giving $`K_\epsilon`$ by polarity. Indeed $`K_\epsilon`$ is the unit sublevel set of the homogeneous extension of $`h_\epsilon`$. Its gradient on the boundary is nonzero by homogeneity, and the radial vector is transverse there, so the second fundamental form is positive definite. Uniform convergence and strict positivity of the gauges give $`K_\epsilon\to K`$.

Let $`H_\epsilon=1/R(h_\epsilon^{-m})`$ and $`J_\epsilon=H_\epsilon-H`$. The input $`f=h^{-m}`$ to (6) gives $`F=\widetilde h^{-m}`$, with the analogous formula for $`h_\epsilon`$. Thus

```math
 B_\epsilon(s,\theta)
 :=\frac{J_\epsilon(V(s,\theta))}{\kappa_m\sqrt{1+s^2}}
 =-H_\epsilon(V(s,\theta))H(V(s,\theta))
 \mathcal R(\widetilde h_\epsilon^{-m}-\widetilde h^{-m})(s,\theta).
\tag{10}
```

This is supported in $`|s|\le C\epsilon`$, and in particular $`J_\epsilon`$ vanishes near $`\pm p`$. With $`t=s/\epsilon`$ we have

```math
 \epsilon^{-m-1} B_\epsilon(\epsilon t,\theta)
 \longrightarrow
 m h(p)^{-m-1} H((0,\theta))^2\mathcal R\phi(t,\theta)
\tag{11}
```

smoothly with fixed compact support in $`t`$. Indeed
$`\epsilon^{-2}(\widetilde h_\epsilon^{-m}-\widetilde h^{-m})(\epsilon y)`$
converges in $`C_c^\infty`$ to $`-m h(p)^{-m-1}\phi(y)`$ by Taylor expansion. The hyperplane measure supplies the remaining power $`\epsilon^{m-1}`$. Equation (6) also shows that $`H_\epsilon(V(\epsilon t,\theta))`$ converges smoothly on bounded $`t`$ sets to $`H((0,\theta))`$, since the original denominator stays positive and the scaled difference is $`O(\epsilon^{m+1})`$ in each fixed smooth norm.

Apply (7) with $`J_\epsilon`$ and substitute $`\tau=r/\epsilon`$. By (11) the Fourier transform $`\widehat B_\epsilon(r/\epsilon,\theta)`$ is $`\epsilon^{m+2}`$ times a uniformly rapidly decreasing function of $`r`$ converging to the Fourier transform of the right side of (11). The term $`m(m+1)`$ in (7) therefore tends to zero after integration. The other term gives, by the Euclidean slice formula,

```math
\begin{aligned}
 \lim_{\epsilon\downarrow0}(C^{-1}J_\epsilon)(p)
 &=-\frac{h(p)^{-m-1}}{(2\pi)^m}
 \int_{\mathbb R^m}|\xi|^2 H((0,\xi/|\xi|))^2
                 \widehat\phi(\xi)\,d\xi\\
 &\le -h(p)^{-m-1}(-\Delta\phi(0))
 =-\beta h(p)^{-m-1}\operatorname{tr}A(p).
\end{aligned}
```

Here we used $`H\ge1`$ and the nonnegativity in (8). Combining with (5), we obtain $`(C^{-1}H_\epsilon)(p)<0`$ for all sufficiently small $`\epsilon`$. Thus $`IK_\epsilon`$ cannot be the polar of a zonoid. Undo the fixed linear normalization. This proves density and, with closedness of the opposite property, the theorem. $`\square`$

## Reviewed companion from the December campaign

PASS R204 upgrade only; dense-open generic obstruction already main, here every symmetric polytope n≥3. Schneider 2001 Busemann area ridge mechanism prior; AIM Problem10 generic prior main. Audit: facet radial powers piecewise smooth, negative normal derivative jumps on ridge sets; equator rotation directional sum reciprocal transform exactly (1); positive zonoid generating measure restricted by cosine injectivity, absolutely continuous on each ridge equator, intersections null so add masses. Divergence theorem distribution Laplacian balances sum jumps, explicit sheet Laplacian m² f+m(m+1)f|grad log rho|². Affine John position support ≥1, contact decomposition gives average h≤n c_n. For n≥4 Jensen average reciprocal and sphere recurrence contradiction; for n=3 latitude RMS derivative Cauchy, even Legendre energy evaluation bound <2/3 using central binomial recurrence, gives >3/2 contradiction. Hausdorff continuity and closed zonoids density. No general smooth characterization. See [schneider-generic-busemann-polar-intersection-nonzonoid](supporting/schneider-generic-busemann-polar-intersection-nonzonoid.md).
