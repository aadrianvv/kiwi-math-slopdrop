> **ID:** `R206` · **Category:** Partial result on an externally posed problem
> **Field:** Discrete geometry and tilings · **Source Year:** 1999
> **Target / Source:** [Campi–Colesanti–Gronchi, p. 79](https://rendiconti.dmi.units.it/volumi/31/06.pdf#page=1)
> **Verification Status:** ⬜ No Lean verification or computational proof
> **Second Proof:** [Sharp upper tail and global maximality for sufficiently high moments](HIGH-MOMENTS.md)
> **Scope & Prior-Work Credit:** Sharp local comparison for each real $`p\ge1`$; global comparison for all sufficiently large $`p`$ at each fixed dimension and sample size. Planar global maximality and the random-simplex second moment are prior cases. **No global all-moment result** is claimed.
> **Epistemic Status:** Proposed AI-assisted proofs, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED (AI full read) · [report](../../../review/reports/r206.md)

---

# Sylvester volume moments: sharp local simplex maximality and the high-moment theorem

## 1. Result and scope

[Campi, Colesanti and Gronchi (1999), p. 79](https://rendiconti.dmi.units.it/volumi/31/06.pdf#page=1) ask whether simplices uniquely maximize every volume moment of real order $`p\ge1`$ of the convex hull of independent uniform points of a unit-volume convex body. We give a sharp **local** comparison for every such exponent and, in the [companion proof](HIGH-MOMENTS.md), a **global** comparison for all sufficiently large exponents. The latter threshold may depend on both dimension and sample size.

For a convex body $`K\subset\mathbb R^d`$ (compact and convex with nonempty interior), $`d\ge2`$, let $`X_1,\ldots,X_n`$ be independent uniform points of $`K`$. Fix $`n\ge d+1`$ and any real $`p\ge1`$. Set

```math
 M(K)=\mathbb E\left(\frac{|\operatorname{conv}(X_1,\ldots,X_n)|}{|K|}\right)^p,\qquad
 \alpha(K)=1-\frac{|K|}{\min\{|T|:T\supset K,\ T\text{ a simplex}\}} .
```

Both quantities are invariant under invertible affine maps. Write $`\Delta`$ for a simplex of volume one. Let $`\sigma`$ be uniform probability on a facet of $`\Delta`$, and in that facet's barycentric coordinates $`(x_1,\ldots,x_d)`$ put

```math
 R(x)=1-d\min_i x_i,\qquad
 G(x)=n\,\mathbb E|\operatorname{conv}(x,Y_2,\ldots,Y_n)|^p-(n+p)M(\Delta)
```

with the $`Y_i`$ independent uniform in $`\Delta`$. In the formula for $`G`$ we identify barycentric coordinates with actual points.

**Theorem.** For each fixed $`(d,n,p)`$ there is a strict local maximum at simplices, with exact first-order coefficient

```math
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}
 \inf_{0<\alpha(K)\le\delta}
 \frac{M(\Delta)-M(K)}{\alpha(K)}
 = c_{d,n,p}:=\frac{\int R G\,d\sigma}{\int R\,d\sigma}>0 .} \tag{1}
```

More precisely,

```math
 M(\Delta)-M(K)\ge c_{d,n,p}\alpha(K)-O_{d,n,p}\big(\alpha(K)^{1+1/d}\big).
 \tag{2}
```

A family of polytopes realizes the limiting coefficient. For the affine Banach–Mazur distance to simplices, the corresponding power $`d`$ in the local lower bound is optimal. Here and below strictness is understood modulo affine equivalence.

### Relation to the global problem

The normalization by $`|K|`$ is equivalent to the unit-volume convention by affine invariance. Set $`U_K=|\operatorname{conv}(X_1,\ldots,X_n)|/|K|`$, so $`M(K)=\mathbb E U_K^p`$. The [companion](HIGH-MOMENTS.md) proves that for each fixed $`d,n`$ there is $`p_0(d,n)<\infty`$ such that for every real $`p\ge p_0(d,n)`$ **simplices are the only global maximizers**, with uniform sharp deficit estimates for high moments and for $`\Pr(U_K>1-t)`$ as $`t\downarrow0`$. The proof must handle bodies depending on $`t`$ or $`p`$; this result is not a consequence of a fixed-$`p`$ local comparison.

We do **not** settle all smaller moments in higher dimensions. In particular, when $`n=d+1`$ and $`p=1`$, the probability that the hull of $`d+2`$ independent uniform points is a simplex equals $`(d+2)M(K)`$ by exchangeability and general position. This classical maximization problem is covered only locally here.

### Earlier results and nearby models

- [Ambrus–Böröczky, Conjecture 1 and Theorem 2](https://arxiv.org/pdf/1005.5024v2#page=5) record the global result in the plane for **every** $`n\ge3`$, $`p\ge1`$, with triangles as the only maximizers, crediting Blaschke, Dalla–Larman and Giannopoulos. Their [Theorem 5](https://arxiv.org/pdf/1005.5024v2#page=8) also gives the sharp quadratic Banach–Mazur order for $`d=2,n=3`$. These are not claimed as new.
- For $`n=d+1,p=2`$, put $`L_K^{2d}=\det(\operatorname{Cov}(X_1))/|K|^2`$. Expanding the squared determinant of the independent augmented rows $`(1,X_i)`$ gives $`M(K)=(d+1)!\,L_K^{2d}/(d!)^2`$. Thus the [2026 isotropic-constant preprint, simplex inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-sharp-entropy-bound-and-the-simplex-inequality-for-isotropic-constants-October-5-2026/build/manuscript/introduction.tex) already proposes the global result in this case. It is not an input to either proof here.
- These statements concern the ordinary hull with **no symmetry restriction** on its container. They do not solve the two [symmetric variants of Meckes](https://arxiv.org/pdf/math/0305411v1#page=1) or optimize the probability of a prescribed combinatorial type such as a cyclic polytope; compare [Kabluchko–Panzo, §§1–2](https://arxiv.org/pdf/2501.16166v2#page=2).

## 2. A sharp inequality on the facet

On the probability simplex $`\{x_i\ge0,\sum_{i=1}^d x_i=1\}`$ with uniform probability $`\sigma`$, write $`b=(1/d,\ldots,1/d)`$. Suppose $`G`$ is continuous, symmetric, convex, and has mean zero. If $`h`$ is any continuous nonnegative convex function with $`h(b)=0`$, then

```math
 \int hG\,d\sigma\ \ge
 \frac{\int RG\,d\sigma}{\int R\,d\sigma}\int h\,d\sigma . \tag{3}
```

Equality is possible for $`h=R`$. The coefficient is strictly positive if $`G`$ is strictly convex.

First average $`h`$ over permutations, preserving all hypotheses and both integrals involving $`h`$. Sort the coordinates decreasingly and set

```math
 z_j=j(x_j-x_{j+1}),\qquad x_{d+1}=0,\qquad
 x=\sum_{j=1}^d z_j b_j,
```

where $`b_j`$ has its first $`j`$ coordinates equal to $`1/j`$ and the rest zero. This affine bijection from the ordered chamber to the full simplex makes $`z`$ uniform. We have $`R=\sum_{j<d}z_j`$. Conditional on $`R=r`$, $`x=(1-r)b+rY`$ where $`Y=\sum_{j<d}(z_j/r)b_j`$ has a distribution independent of $`r`$, the weights $`z_j/r`$ being uniform on their probability simplex. Also $`R`$ has density $`(d-1)r^{d-2}`$ for $`0<r<1`$.

Conditional on $`r`$, the partial sums $`u_j=\sum_{i\le j} z_i/r`$ for $`1\le j\le d-2`$ are the increasing order statistics of $`d-2`$ independent uniform variables, by the constant density on the ordered region. Increasing one $`u_j`$ shifts weight from $`b_{j+1}`$ to $`b_j`$. This increases $`x`$ in majorization order, hence cannot decrease either symmetric convex function. Explicitly, the first $`j`$ coordinates rise equally at the expense of the $`(j+1)`$-st, and all of them were already at least as large. The reverse transfer is an averaging of permutations: for a sorted new vector with first $`j`$ coordinates $`a_i`$ and next coordinate $`a`$, a transfer of amount $`t`$ back from each $`a_i`$ to $`a`$ is a mixture of swaps $`(i,j+1)`$ with weights $`t/(a_i-a)`$ and the identity with remaining weight, since $`a_i-a\ge(j+1)t`$ when $`t>0`$. The conclusion holds also for componentwise increases of the ordered $`u_j`$ by moving coordinates from last to first.

Both functions are therefore nondecreasing in each of the independent uniforms, since order statistics are coordinatewise nondecreasing. They have nonnegative conditional covariance: this follows for one variable by comparing two independent copies and then by induction using conditioning. For $`d=2`$ the conditional variables are constant. Set $`H(r)=\mathbb E[h\mid R=r]`$ and $`J(r)=\mathbb E[G\mid R=r]`$, using the displayed realization with $`Y`$. We obtain

```math
 \mathbb E[hG]\ge\mathbb E[H(R)J(R)].
```

Now $`H`$ is convex with $`H(0)=0`$, so $`H(r)/r`$ is nondecreasing. The function $`J`$ is nondecreasing since the symmetric convex $`G`$ has its minimum at $`b`$ and we move out along rays. Apply the one-variable covariance inequality to $`H(r)/r`$ and $`J(r)`$ under the $`R`$-size-biased law to get (3). If $`G`$ is strictly convex, $`J`$ is strictly increasing because $`Y\ne b`$, so $`\mathbb E[RJ(R)]>\mathbb E R\,\mathbb E J(R)=0`$.

## 3. The first variation and the outer simplex

Write $`\Phi(x_1,\ldots,x_n)=|\operatorname{conv}(x_1,\ldots,x_n)|^p`$. For $`K\subset\Delta`$ of volume $`1-a`$, expansion in the omitted set gives

```math
 M(\Delta)-M(K)=\int_{\Delta\setminus K}G(x)\,dx+O_{d,n,p}(a^2), \tag{4}
```

where $`G`$ is extended by its defining formula to the whole simplex. Indeed $`\Phi\le1`$, so multiple omissions in $`\int_{K^n}\Phi`$ cost $`O_n(a^2)`$, and the normalization is $`(1-a)^{-n-p}=1+(n+p)a+O_{n,p}(a^2)`$.

The function $`G`$ is symmetric under all vertex permutations and is Lipschitz on a fixed reference simplex. For fixed other points the hull volume is convex in the remaining point: for their full-dimensional hull sum the added pyramids over the visible facets, each given by the positive part of an affine function times a constant; in codimension one use the absolute height times the base area divided by $`d`$, and in higher codimension the volume vanishes. These expressions are uniformly Lipschitz because all areas and numbers of facets are bounded at fixed $`d,n,\Delta`$. Taking the $`p`$-th power preserves convexity and bounded Lipschitz constants on this range.

In fact $`G`$ is strictly convex. For distinct $`x,x'\in\Delta`$, choose a hyperplane meeting $`\operatorname{int}\Delta`$ which strictly separates them, and place the other points in that hyperplane with a positive $`(d-1)`$-volume hull, all in the interior. The absolute-height formula gives strict Jensen inequality between $`x,x'`$ at every interior mixing parameter, also after taking the power. For each fixed mixing parameter the strict inequality persists on an open set of positive probability by continuity of hull volume. Averaging proves the claim.

On each facet $`G`$ has mean zero. To see this let $`o`$ be the centroid of $`\Delta`$ and apply (4) to the homothetic shrinkage about $`o`$ with ratio tending to one. The left side vanishes; the normalized omitted volume converges on the boundary to the equal mixture of uniform facet measures, by decomposing into pyramids from $`o`$. All facet means coincide by symmetry, proving the assertion. Thus (3) applies to the $`G`$ of (1) and proves $`c_{d,n,p}>0`$.

A minimum-volume enclosing simplex exists: containing a fixed interior ball and having bounded volume bounds the distances of all vertices by the cone-volume formula, so use compactness. Each of its facet centroids belongs to $`K`$. Here is a direct proof. Use barycentric coordinates $`\lambda_i`$ of the enclosing simplex $`T`$, indexed $`0,\ldots,d`$. If the center of $`\{\lambda_i=0\}`$ is not in $`K`$, choose an affine function $`l`$ strictly positive on $`K`$ and negative at that center, by separation. Replace just the inequality $`\lambda_i\ge0`$ by $`\lambda_i+t l\ge0`$ for small $`t>0`$. This still encloses $`K`$ and is a simplex with fixed opposite vertex $`v_i`$. Along the edges from $`v_i`$ to $`v_j`$, $`j\ne i`$, the intercept ratios are

```math
 \frac{1+t l(v_i)}{1+t(l(v_i)-l(v_j))}=1+t l(v_j)+O(t^2).
```

Their product has negative derivative since $`\sum_{j\ne i}l(v_j)<0`$, contradicting minimality.

Map such a $`T`$ to the fixed $`\Delta`$, so $`a=\alpha(K)`$. Then, for small $`a`$,

```math
 o+(1-(d+1)a^{1/d})(\Delta-o)\subset K\subset\Delta . \tag{5}
```

Indeed in any linear direction the distance in support value from $`o`$ to the upper support of $`\Delta`$ is at least $`1/(d+1)`$ of the width, by averaging the vertex values. If a point of the inner simplex were lost, a strictly separating halfspace would cut off from $`\Delta`$ a cap of relative height strictly greater than $`a^{1/d}`$. This cap contains a homothetic copy of $`\Delta`$ based at a maximizing vertex with volume greater than $`a`$.

For $`x`$ on each facet write $`h(x)=\gamma_{K-o}(x-o)-1`$, where $`\gamma`$ denotes the Minkowski gauge. This is continuous, nonnegative and convex there, vanishes at the facet center, and is $`O_d(a^{1/d})`$ by (5). The radial point of $`\partial K`$ has ratio $`1/(1+h(x))`$ from $`o`$. Let $`\tau`$ be the equal mixture of facet probabilities. Radial integration in the pyramids, with radial density $`d r^{d-1}`$ for $`0<r<1`$, gives

```math
 \begin{aligned}
 a&=\int [1-(1+h)^{-d}]\,d\tau
    = d\int h\,d\tau+O_d(a^{1+1/d}),\\
 \int_{\Delta\setminus K}G(x)\,dx
   &=d\int hG\,d\tau+O_{d,n,p}(a^{1+1/d}).
 \end{aligned} \tag{6}
```

Here $`\int h=O_d(a)`$ by the first exact expression and smallness of $`\|h\|_\infty`$; the second error uses the Lipschitz bound for $`G`$ over the radial intervals. Apply (3) facet by facet and insert (6) into (4). This proves (2).

## 4. Attaining the coefficient

We exhibit one family with all facet deficits of the extremal form $`h=\epsilon R`$. In barycentric displacement coordinates $`v_i=\lambda_i-1/(d+1)`$, $`\sum v_i=0`$, put

```math
 P(v)=(d+1)\max_i(-v_i),\qquad
 P_\epsilon(v)=\left(1-\epsilon\frac{d-1}{d+1}\right)P(v)
      +\epsilon d\max_{i<j}(-v_i-v_j).
```

Here $`P`$ is the gauge of $`\Delta-o`$ and $`P_\epsilon`$ is convex and positively homogeneous for small $`\epsilon>0`$. On a facet $`\lambda_i=0`$, $`P_\epsilon=1+\epsilon(1-d\min_{j\ne i}\lambda_j)`$. Consequently $`K_\epsilon=\{P_\epsilon\le1\}`$ in these coordinates lies in $`\Delta`$, contains all facet centers, and contains the concentric shrinkage of ratio $`1/(1+\epsilon)`$. With $`a_\epsilon=1-|K_\epsilon|`$, (4) and the radial calculation give

```math
 a_\epsilon=d\epsilon\int R\,d\sigma+O(\epsilon^2),\qquad
 M(\Delta)-M(K_\epsilon)=c_{d,n,p}a_\epsilon+O(\epsilon^2).
```

We must ensure that minimizing over enclosing simplices does not change the first-order term. Every minimizing simplex $`T_\epsilon`$ converges to $`\Delta`$ as $`\epsilon\downarrow0`$: compactness holds as before, and any limit contains $`\Delta`$ and has volume at most one. Relabel vertices correspondingly. Let $`B`$ be the matrix taking $`\Delta`$-barycentric coordinates to $`T_\epsilon`$-barycentric coordinates. Its columns sum to one, $`B\to I`$, and $`\det B=1/|T_\epsilon|\ge1`$ for small $`\epsilon`$, by the determinant on the sum-zero hyperplane. On $`K_\epsilon`$ all coordinates of $`B\lambda`$ are nonnegative. Applying this to the shrunk vertices gives $`B_{ij}\ge-O_d(\epsilon)`$ for $`i\ne j`$. Put $`E=B-I`$. Expanding the determinant gives

```math
 0\le\det B-1=\operatorname{tr} E+O_d(\|E\|^2)
 =-\sum_{i\ne j}B_{ij}+O_d(\|E\|^2).
```

Thus the sum of positive off-diagonal entries is $`O_d(\epsilon+\|E\|^2)`$; the column sums give the same bound on $`\|E\|`$. Since $`\|E\|\to0`$, $`\|E\|=O_d(\epsilon)`$. Now the included center of each facet $`\lambda_i=0`$ gives $`\sum_{j\ne i}B_{ij}\ge0`$. Hence $`\operatorname{tr}E\le0`$ and $`\det B=1+O_d(\epsilon^2)`$. We obtain $`\alpha(K_\epsilon)=a_\epsilon+O_d(\epsilon^2)`$, as required for (1).

## 5. Banach–Mazur power

Use the multiplicative distance

```math
 D(K)=\inf\{\lambda\ge1:S\subset K\subset z+\lambda S,\ S\ \text{a simplex},\ z\in\mathbb R^d\}.
```

We have $`\alpha(K)\le1-D(K)^{-d}`$ by comparing enclosing volumes, while (5) gives $`D(K)-1=O_d(\alpha(K)^{1/d})`$ for small $`\alpha`$. Consequently (2) implies $`M(\Delta)-M(K)\ge c'_{d,n,p}(D(K)-1)^d`$ near simplices, with $`c'_{d,n,p}>0`$.

This power cannot be decreased. Truncate one corner by taking $`K=\Delta\cap\{\lambda_0\le1-\epsilon\}`$. Its volume loss is $`\epsilon^d`$, so (4) gives a moment difference $`O(\epsilon^d)`$. Every inscribed simplex has volume at most $`1-\epsilon`$ for $`0<\epsilon\le1/2`$. Indeed maximize the absolute barycentric determinant at vertices, by separate convexity. Each column is then a coordinate unit vector other than $`e_0`$, or $`(1-\epsilon)e_0+\epsilon e_j`$ with $`j\ne0`$. If there are $`k\ge1`$ columns of the second type, multilinearity bounds the absolute determinant by $`k(1-\epsilon)\epsilon^{k-1}\le1-\epsilon`$, since exactly one choice of $`e_0`$ is necessary for a nonzero term; for $`k=0`$ the determinant vanishes. Hence

```math
 D(K)\ge\left(\frac{1-\epsilon^d}{1-\epsilon}\right)^{1/d}
 =1+\epsilon/d+O(\epsilon^2).
```

This proves the stated sharpness. $`\square`$

## Reviewed companion from the December campaign

# K1565 — PASS, support for R206, not a second high placement Full source: `sylvester-ordinary-homothetic-frusta.md`. The theorem is exact tetrahedral optimality (equality only tetrahedra) for ordinary three-dimensional homothetic frusta; it is NOT unrestricted three-dimensional Sylvester–Blaschke or planar convex-position probability. For fixed truncation ratio η, normalize transverse area by the planar affine invariance. The parallel-chord deformation reduces to triangles, with strictness from a nonaffine velocity and the signed determinant changing sign under a suitable four-point choice (strict on a neighborhood). For triangular frusta the small-ratio regime uses fourth-root concavity for the lift zonoid, tangency to the tetrahedral value and the apex potential; intermediate ratios use the whitened-ball tangent and a degree-five Hermite upper majorant (sixth derivative nonpositive), incorporating the exact radial moments. At large ratio covariance Jensen and radial cone integration reduce to polynomial positivity. Independent execution of the embedded rational certificate passed: degree 348 all 349 Bernstein coefficients strictly positive (min/max 1.4268983511608075e-16), degree 12 all 13 positive. The exact numerical boundaries .385 and .55 are thus covered, without reliance on floating-point estimates. Replay source /tmp/kiwi-integrate/verify-K1565.py and log /tmp/kiwi-integrate/K1565-replay.log. Priority: tetrahedral/ball values are classical (Buchta–Reitzner, 2001), parallel-chord extremal tool credited to Saroglou. Exact frustum claim not located in current targeted searches, including the competing AI catalogue; negative search is not certification. Keep as scoped R206 support. See [sylvester-ordinary-homothetic-frusta](supporting/sylvester-ordinary-homothetic-frusta.md).
