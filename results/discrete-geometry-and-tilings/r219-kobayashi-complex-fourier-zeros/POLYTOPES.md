# A convex polytope is determined among all convex bodies by its complex Fourier zero set

[R219: statements, scope and planar proof](PROOF.md) · [Symmetry case](SYMMETRY.md)

Let $`A\subset\mathbb R^d`$ be a convex body (compact, convex, nonempty interior). Work in Laplace coordinates, using the complex **bilinear** dot product:

```math
F_A(z)=\frac{1}{|A|}\int_A e^{z\cdot a}\,da,\qquad
Z(A)=\{z\in\mathbb C^d:F_A(z)=0\}.
```

The usual complex Fourier zero set differs just by an invertible complex scalar change of variables. No multiplicities are supplied.

**Theorem.** Let $`P`$ be a full-dimensional convex polytope and $`K`$ an arbitrary convex body in the same dimension. If $`Z(K)=Z(P)`$ as sets, then $`K`$ is a translate of $`P`$.

**Stronger one-sided statement.** If $`Z(K)\subseteq Z(P)`$, then $`K`$ is a polytope and $`P=K+S`$ for some polytope $`S`$, possibly of lower dimension. Moreover at a generic wall of the common refinement of the normal fans, a nonzero edge length for $`K`$ divides the corresponding edge length for $`P`$ in an integer ratio.

Kobayashi's question is stated by Bianchi in [1, Problem 2] and [2, Problem 3.24]. Chen's [3, Theorem 1.3] assumes, for each of the two bodies, a positive-measure set of directions with positive antipodal surface area densities. Polytopes have purely atomic surface area measure for $`d\ge2`$ and are outside that hypothesis. The argument here uses no curvature assumptions on the competing body.

The data here are not the transform values on a specified hypersurface as in [Engel](https://link.springer.com/article/10.1007/s00454-022-00467-9), nor is the question which curves a polytopal zero set can contain as in [Kolountzakis–Spyridakis](https://arxiv.org/abs/2404.03405).

The proof has two parts. A logarithmic scaling limit detects polyhedrality even when multiplicities are unknown. Once both bodies are polytopes, tilting in real directions detects individual edge lengths. In dimension one the statements already follow from the zeros $`2\pi\mathrm i n/L`$ for an interval of length $`L`$, $`n\in\mathbb Z\setminus\{0\}`$. Assume $`d\ge2`$.

## 1. A homogeneous limit with a prescribed real trace

Write $`z=x+\mathrm i y`$, where $`x,y\in\mathbb R^d`$, and let $`h_A(x)=\max_{a\in A} x\cdot a`$ be the support function. Set

```math
u_t(z)=t^{-1}\log|F_K(tz)|,\qquad
U_R(z)=\frac{1}{\log R}\int_1^R u_t(z)\,\frac{dt}{t}.
```

For $`t>0`$, $`u_t`$ is plurisubharmonic, $`u_t(0)=0`$, and $`u_t(z)\le h_K(x)`$. On the real subspace, $`u_t(x)\to h_K(x)`$ as $`t\to\infty`$ by integrating over any fixed positive-volume cap near the support plane. On each ball centered at zero the $`L^1`$ norms of the $`u_t`$ are uniformly bounded: the positive parts are bounded by the upper estimate and the integrals are nonnegative by the submean inequality.

We may thus take a sequence $`R\to\infty`$ for which $`U_R`$ converges in distributions to $`U`$ (local weak compactness of signed measures). For each $`a>0`$, with $`D_a(z)=az`$, one has

```math
D_a^*U=aU,\qquad U(x-\mathrm i y)=U(x+\mathrm i y). \tag{1}
```

Indeed $`u_t(az)=a u_{at}(z)`$, and changing the averaging interval from $`[1,R]`$ to $`[a,aR]`$ costs $`O_a(1/\log R)`$ in local $`L^1`$. The second identity follows by complex conjugation.

For any nonnegative radial smooth approximate identity $`\rho_\epsilon`$ of integral one supported in $`|z|\le\epsilon`$, and each real $`x`$,

```math
h_K(x)\le (U*\rho_\epsilon)(x)
\le \sup_{|x'-x|\le\epsilon}h_K(x'). \tag{2}
```

The lower inequality follows by applying the submean property to $`u_t`$ at $`x`$, averaging and passing to the limit. The upper one follows directly from the upper estimate. This avoids having to restrict a distribution to the real subspace.

Use $`d^c=\mathrm i(\bar\partial-\partial)`$ on functions, so $`dd^c=2\mathrm i\partial\bar\partial`$, and let

```math
T=dd^c U.
```

This is a closed real $`(1,1)`$-form with measure coefficients: the complex Hessians of the $`u_t`$ are positive in distributions, and the same holds in the limit. Indeed each constant-direction Hermitian quadratic form of the Hessian is a positive distribution and hence a measure; polarization gives the entries. Also

```math
D_a^*T=aT. \tag{3}
```

All derivatives here are distributional, and a measure coefficient is pulled back as a scalar distribution, not as a density. The only facts about such forms used below are elementary properties of exterior differentiation. Type $`(1,1)`$ means invariance under the complex structure on tangent vectors, so if a real covector $`\lambda`$ satisfies $`\lambda\wedge T=0`$, so does its complex rotation.

## 2. Where the limit can be supported

For the polytope $`P`$, there are homogeneous rational functions $`b_v`$ of degree $`-d`$, indexed by its vertices, such that

```math
F_P(z)=\sum_v b_v(z)e^{v\cdot z}. \tag{4}
```

To see this, triangulate $`P`$ using only its vertices. For a simplex with vertices $`v_0,\dots,v_d`$ put $`s_j=v_j\cdot z`$. Its unnormalized integral is $`d!`$ times its volume times

```math
\sum_{j=0}^d \frac{e^{s_j}}{\prod_{i\ne j}(s_j-s_i)} .
```

Indeed the integral of $`e^{\sum_j s_j\lambda_j}`$ on the standard simplex in barycentric coordinates is the convolution at $`1`$ of $`e^{s_j t}1_{t\ge0}`$ for $`0\le j\le d`$; the displayed sum follows by partial fractions of the Laplace transform $`\prod_j(p-s_j)^{-1}`$. Each $`b_v`$ in (4) is nonzero as a rational function: at generic real $`x`$ strictly exposing $`v`$, every simplex containing $`v`$ contributes positively to $`b_v(x)`$.

Let $`\mathcal H`$ be the finite arrangement of distinct real hyperplanes

```math
(v-w)\cdot x=0,\qquad v,w\text{ distinct vertices of }P,
```

and let $`\mathcal W`$ denote their union in $`\mathbb C^d`$ (the coordinate $`y`$ is unrestricted). Let $`B(z)`$ be the product of nonzero homogeneous numerators and denominators of the $`b_v`$. Outside $`\mathcal W\cup\{B=0\}`$, one term of (4) dominates at $`tz`$ for all large $`t`$, locally uniformly in $`z`$. In fact it corresponds to the unique maximizing $`v\cdot x`$ and has a nonvanishing coefficient after factoring out $`t^{-d}`$. Thus $`F_P(tz)\ne0`$ there locally for all large $`t`$, and so $`F_K(tz)\ne0`$ by the assumed inclusion. Hence $`dd^c u_t`$ vanishes there locally for all large $`t`$; the contribution from any fixed initial interval vanishes in the limit. We have proved

```math
\operatorname{supp} T\subseteq\mathcal W\cup\{B=0\}. \tag{5}
```

## 3. Removing the complex exceptional set

In fact $`\operatorname{supp}T\subseteq\mathcal W`$. Suppose otherwise, and on $`\operatorname{supp}T\setminus\mathcal W`$ take the least order $`k\ge1`$ of vanishing of the nonzero polynomial $`B`$. At a point $`z_0`$ attaining it, some partial derivative $`G`$ of $`B`$ of order $`k-1`$ has nonzero differential. This homogeneous polynomial vanishes everywhere on $`\operatorname{supp}T\setminus\mathcal W`$. Near $`z_0`$ the support of $`T`$ is therefore contained in the smooth complex hypersurface $`M=\{G=0\}`$.

Locally $`T`$ must be a constant multiple of integration over $`M`$. Indeed choose holomorphic coordinates with first coordinate $`G=s+\mathrm i t`$. Since $`sT=tT=0`$ and $`dT=0`$, we have $`ds\wedge T=dt\wedge T=0`$. Thus $`T`$ has only a $`ds\wedge dt`$ coefficient, a measure supported on $`s=t=0`$. Its derivatives in all remaining real coordinates vanish by closedness. On a coordinate box this is a constant times $`\delta_{(0,0)}(s,t)`$ tensored with Lebesgue measure in the remaining coordinates, which gives the asserted integration form.

Since $`G`$ is homogeneous, positive dilations preserve $`M`$. Pulling the integration form back by $`D_a`$ for $`a\ne1`$ sufficiently close to one leaves it unchanged on a smaller neighborhood of $`z_0`$. This contradicts (3) unless the multiple is zero, contrary to $`z_0\in\operatorname{supp}T`$.

## 4. The real walls force independence of the imaginary variables

First $`T`$ puts no mass on intersections of distinct hyperplanes from $`\mathcal H`$. In real orthonormal coordinates applied to both $`x`$ and $`y`$, such an intersection has the form $`L=\{x_1=x_2=0\}`$. For $`i=1,2`$ let

```math
f_\epsilon(x)=x_i\chi(x_1/\epsilon,x_2/\epsilon)
```

with $`\chi`$ smooth, compactly supported and equal to one near zero. We have $`f_\epsilon T\to0`$, whereas $`df_\epsilon`$ is uniformly bounded and tends pointwise to $`1_L dx_i`$. Thus, using closedness,

```math
dx_i\wedge(T|_L)=\lim_{\epsilon\downarrow0}d(f_\epsilon T)=0
```

by dominated convergence of the measure coefficients, where $`T|_L`$ denotes their restriction as measures, not a pullback. Type $`(1,1)`$ gives $`dy_i\wedge(T|_L)=0`$ as well. A two-form divisible by these four independent covectors is zero.

Consider next any open wall piece away from the other walls, using coordinates with that wall defined by $`x_1=0`$. Choose a connected component, so the remaining real coordinates $`x'=(x_2,\dots,x_d)`$ range over an open cone $`C`$, and all imaginary coordinates are free. Locally $`x_1T=0`$, so $`dx_1\wedge T=0`$ and also $`dy_1\wedge T=0`$. It follows that only the $`dx_1\wedge dy_1`$ coefficient is present. Closedness says that all its derivatives in the remaining coordinates $`x',y'`$ vanish. Hence on this piece the coefficient measure has the form

```math
\delta_0(dx_1)\,\mu(dy_1)\,dx'\,dy'
```

for a locally finite measure $`\mu`$ on the line. The same representation holds for all $`y_1\in\mathbb R`$ by gluing the local intervals on that line. The local representations agree by connectedness of $`C\times\mathbb R^{d-1}`$ in the remaining coordinates. Here and above, the distributional fact that zero derivatives give constants follows for example by local convolution.

Equation (3) gives $`\mu(aE)=a\mu(E)`$ for $`a>0`$. Explicitly, under pullback the two-form supplies $`a^2`$, the scalar measure coefficient supplies the Jacobian $`a^{-2d}`$, and the tangential Lebesgue factors supply $`a^{2d-2}`$. The coefficient is even in $`y_1`$ by (1), since it is $`(\partial_{x_1}^2+\partial_{y_1}^2)U`$. Thus $`\mu`$ is a constant multiple of Lebesgue measure: it has no atom at zero and $`\mu((0,r])=r\mu((0,1])`$. Consequently the entire form $`T`$ is independent of $`y`$. Indeed each piece has this property, its domain in $`x`$ does not depend on $`y`$, and the intersections have zero mass.

By taking the trace, $`\Delta U`$ is independent of $`y`$. Each $`\partial_{y_j}U`$ is therefore a harmonic distribution on **all** of $`\mathbb R^{2d}`$, hence smooth by Weyl's lemma. It is homogeneous of degree zero by (1), so constant by continuity at the origin, and zero by the conjugation symmetry. Thus $`U`$ is independent of $`y`$ as well. From (2) its smoothings converge locally uniformly to $`h_K(x)`$ throughout $`\mathbb C^d`$, so $`U=h_K(x)`$ as a distribution.

Off $`\mathcal W`$, $`dd^c h_K(x)=0`$. Since this function is independent of $`y`$, its ordinary real Hessian in $`x`$ is zero there. Therefore $`h_K`$ is linear on each chamber of the finite arrangement $`\mathcal H`$, using homogeneity. Each linear piece is a global supporting linear form by convexity. By continuity $`h_K`$ is their finite maximum, proving that $`K`$ is a polytope.

## 5. Real tilts determine the edge jumps

Use now the union of the two arrangements from the vertex differences of $`P`$ and of $`K`$. At a point $`w`$ of one wall, away from all other walls, each exposed face

```math
A^w=\{a\in A:w\cdot a=h_A(w)\},\qquad A=P,K,
```

is either a point or an edge parallel to the unit wall normal $`e`$. Indeed every difference between two maximizing vertices must be parallel to $`e`$. Denote the length by $`L_A`$, set to zero for a point. Crossing this wall in the direction $`e`$ changes the gradient of $`h_A`$ by $`L_A e`$: among the maximizing vertices, the two sides choose the endpoints with smallest and largest $`e`$-coordinate.

For $`t>0`$ consider the entire functions of one variable

```math
G_{A,t}(s)=\frac{F_A(tw+se)}{F_A(tw)}.
```

The denominator is positive and $`G_{A,t}(0)=1`$. As $`t\to\infty`$ they converge locally uniformly to the Laplace transforms in direction $`e`$ of the uniform probabilities on $`A^w`$.

Here is a verification of that limit. For a point the exponential tilt concentrates there by comparing the complement of any neighborhood with a cap having strictly larger $`w`$-coordinate. For an edge translate its midpoint to zero, writing the translated point as $`re+b`$, $`b\in e^\perp`$, and the translated polytope as $`A_0`$. We have $`w\cdot e=0`$ and $`h_{A_0}(w)=0`$. In the integral make the change $`b=c/t`$. The projection $`D`$ of $`A_0`$ onto $`e^\perp`$ has $`0`$ as the unique maximizer of $`w\cdot b`$. On its polyhedral cone $`\mathbb R_+ D`$ we thus have $`w\cdot c\le-\eta |c|`$ for some $`\eta>0`$, by checking its finitely many generating rays. For $`c`$ in this cone and $`|r|<L_A/2`$, the point $`re+c/t`$ belongs to $`A_0`$ for all large $`t`$: the facet inequalities active at $`re`$ contain the whole edge in their equality planes and hold on adding $`c/t`$ by projection, and the others have strict slack. For $`|r|>L_A/2`$ membership eventually fails. Therefore, after canceling the common $`t^{-(d-1)}`$ in the ratio, dominated convergence applies to

```math
1_{A_0}(re+c/t)e^{w\cdot c}e^{sr},
```

using a fixed bounded range of $`r`$ and the exponential majorant in $`c`$, uniformly on compact sets of $`s`$. The integral in $`c`$ cancels and the remaining measure in $`r`$ is uniform on the edge. Undoing the translation multiplies the transform by a nonzero exponential.

The limiting transform thus has no zeros when $`L_A=0`$ and otherwise has precisely the zeros

```math
\frac{2\pi\mathrm i n}{L_A},\qquad n\in\mathbb Z\setminus\{0\}. \tag{6}
```

Inclusion of the original complex zero sets implies inclusion of the zeros of $`G_{K,t}`$ in those of $`G_{P,t}`$ for each $`t`$. This persists for the limits: every zero of the first limit is approached by zeros of the first family by Rouché's theorem on successively smaller circles, and hence is a zero of the second limit by local uniform convergence. Neither limit is identically zero since both equal one at zero. This argument uses no multiplicities.

**Equality case.** If the original zero sets coincide, the limiting zero sets coincide by applying this in both directions. Thus $`L_K=L_P`$ on every open wall piece by (6). The gradient of $`h_P-h_K`$ has zero jump across each wall. Any two chambers are connected by a polygonal path crossing one wall at a time away from intersections, so this gradient is the same on every chamber. By continuity and homogeneity $`h_P-h_K`$ is linear, proving the translation assertion.

**One-sided case.** Under just $`Z(K)\subseteq Z(P)`$, if $`L_K>0`$ then the zero $`2\pi\mathrm i/L_K`$ must equal $`2\pi\mathrm i n/L_P`$ for some positive integer $`n`$. Thus $`L_P=n L_K`$. If $`L_K=0`$ we still have $`L_P\ge L_K`$. The continuous piecewise linear homogeneous function $`h_P-h_K`$ is convex: on a generic line of direction $`v`$ avoiding wall intersections and crossing transversely, the slope increases at each crossing by $`(L_P-L_K)|v\cdot e|\ge0`$. Approximate arbitrary segments by such segments and use continuity. As in §4 this function is the maximum of its finitely many linear pieces, hence the support function of a polytope $`S`$. This gives $`P=K+S`$. $`\square`$

## Sources

1. G. Bianchi, [The covariogram and Fourier–Laplace transform in $`\mathbb C^n`$](https://arxiv.org/pdf/1312.7816v2#page=2), Problem 2, attributing the question to T. Kobayashi (1986).
2. G. Bianchi, [The covariogram problem](https://people.dimai.unifi.it/bianchi/lavori/covariogram_survey14.pdf#page=22), Problem 3.24.
3. S. Chen, [Solutions to Bianchi's covariogram problem and Kobayashi's Fourier zero-set problem for $`C^2_+`$ convex bodies](https://hexagonmath.org/pdf/2611.00679v2#page=3), Theorem 1.3, preprint (2026).
