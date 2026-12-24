# Near-full random hulls and global simplex maximality for sufficiently high moments

[Main entry: R206](PROOF.md) · [Internal review](../../../review/reports/r206.md)

## 1. Statements

Fix integers $`d\ge2`$ and $`n\ge d+1`$. Constants and error functions may depend on these two integers. For a convex body $`K\subset\mathbb R^d`$, let $`X_1,\ldots,X_n`$ be independent uniform points of $`K`$. Put

```math
 U_K=\frac{|\operatorname{conv}(X_1,\ldots,X_n)|}{|K|},\qquad
 F_K(t)=\Pr(U_K>1-t),\qquad M_p(K)=\mathbb E U_K^p,
```

and let

```math
 \alpha(K)=1-\frac{|K|}{\min_{S\supset K,\ S\text{ a simplex}}|S|}.
```

Write $`x_+=\max(x,0)`$, $`\Delta`$ for a fixed volume-one simplex,
$`m=d+1`$, $`D=dm`$, $`b=d-1`$, and $`(n)_k=n!/(n-k)!`$. The distributions and the enclosing-simplex deficit are affine invariant.

**Theorem 1 (near-full hulls).** As $`t\downarrow0`$,

```math
 F_\Delta(t)\sim C t^D,\qquad C=\frac{(n)_m(d!)^m}{D!}.
```

Uniformly over all convex bodies $`K`$, with $`a=\alpha(K)`$,

```math
 \boxed{\displaystyle F_\Delta(t)-F_K(t)\ \ge
 (1-o(1))F_\Delta(t)
 \left[1-\left(1-\frac{a}{bt}\right)_+^D\right].} \tag{1}
```

In particular, for all sufficiently small $`t>0`$ the only maximizers of $`F_K(t)`$ are simplices.

**Theorem 2 (high moments).** As the real exponent $`p\to\infty`$,

```math
 M_p(\Delta)\sim (n)_m(d!)^m p^{-D}.
```

Uniformly over $`K`$,

```math
 \boxed{\displaystyle M_p(\Delta)-M_p(K)\ \ge
 (1-o(1))M_p(\Delta)\,[1-\exp(-p a/b)].} \tag{2}
```

In particular, there is a finite $`p_0(d,n)`$ such that for every $`p\ge p_0(d,n)`$ the only maximizers of $`M_p`$ are simplices.

Both profiles are sharp, including the first-order regime: the ratio of the left side to the right side without $`1-o(1)`$ tends to one along suitable nonsimplices with $`a/t`$ or $`pa`$ tending to any prescribed value in $`[0,\infty]`$. The estimates are uniform even if the body changes with $`t`$ or $`p`$, not just comparisons for each fixed competitor.

[Campi–Colesanti–Gronchi, 1999, pp. 79–82](https://rendiconti.dmi.units.it/volumi/31/06.pdf) conjectured global simplex maximality for every $`n\ge d+1`$, $`p\ge1`$. The model here uses the ordinary hull in an arbitrary convex body. See the [main entry](PROOF.md) for the prior planar result and special cases. Theorem 2 gives the high-moment range for every fixed dimension and sample size; it neither gives a uniform threshold in $`d,n`$ nor settles all small moments, in particular the classical expected-volume conjecture. The method does not use isotropic-constant results. We use the elementary facet and enclosing-simplex facts from the companion [local argument](PROOF.md) (L), restated below. The uniform large-$`p`$ claim does not follow from fixed-$`p`$ local maximality.

## 2. Constraints forced by large hulls

We first prove a localization lemma that allows the container itself to change. Throughout, convergence of compact convex sets is Hausdorff convergence. All limits of containers here have interior.

**Lemma.** Suppose $`K_j\to T`$ and $`t_j\downarrow0`$. If the event $`U_{K_j}>1-t_j`$ is possible infinitely often, then $`T`$ is a polytope with $`q\le n`$ vertices. Along this sequence,

```math
 F_{K_j}(t_j)=O(t_j^{dq}).
```

If $`T`$ is a simplex, the probability of the event with a hull that is not a simplex is $`o(t_j^D)`$.

**Proof.** A hull $`P\subset K_j`$ in the event converges uniformly to $`T`$: any subsequential limit is contained in $`T`$ with equal volume, hence equals $`T`$. Moreover one may take convergent subsequences of its generating points. This proves the first assertion. We can restrict to indices for which the event is possible, write $`t=t_j`$, and choose one deterministic reference hull $`Q\subset K_j`$ in the event at each such index.

Take disjoint small neighborhoods $`U_v`$ of the vertices $`v`$ of $`T`$. For each $`v`$ choose $`d`$ incident facets whose normals are independent, possible since the normal cone has full dimension. We claim that for each pair $`(v,F)`$ so chosen, some sample point in $`U_v`$ lies within $`O(t)`$ of one of a bounded number of deterministic hyperplanes approaching the plane of $`F`$. All constants may depend on $`T,n`$ and the neighborhoods.

Indeed, take a closed $`(d-1)`$-ball $`B`$ of positive area in the relative interior of $`F`$, close enough to $`v`$ that a linear functional uniquely maximized at $`v`$ on $`T`$ is larger on $`B`$ than on $`T\setminus U_v`$, with strict margin. Over $`B`$ in the outward normal direction to $`F`$ use the upper roofs of $`P`$ and $`Q`$, measuring height relative to $`F`$. These are defined and converge uniformly to zero. For every sufficiently small fixed inward displacement, the displaced ball lies compactly in the interior of $`T`$ and hence in both polytopes eventually; the upper bound follows from Hausdorff convergence. On each vertical line the intervals overlap, so

```math
 \int_B |h_P-h_Q|\ \le\ |P\mathbin{\triangle} Q|\le 2t|K_j|.
```

Both roofs are piecewise affine on boundedly many patches, since the generating point numbers are bounded. There is a pair of affine pieces coinciding with their respective roofs over a common set of area at least a fixed positive fraction of $`|B|`$. Their coefficient difference is $`O(t)`$. Indeed, the integral of the absolute value of any affine function on any such subset dominates a fixed multiple of its coefficient norm: otherwise take a convergent subsequence of normalized coefficients and use that a nonzero affine function has a null zero set. The same observation gives convergence to the plane of $`F`$ of each eligible reference piece since $`h_Q\to0`$. Retain only reference pieces covering at least that fraction of $`B`$; their planes form the desired finite list. The facet of $`P`$ in the chosen pair must contain a generating point in $`U_v`$, by the strict exposing-functional margin and convergence. Its plane differs from the reference piece by $`O(t)`$ over the common bounded region containing all sample projections. This proves the claim.

There are boundedly many ways to assign the $`dq`$ requirements to reference planes and sample indices. A given sample can be used for only one $`v`$, and its assigned normals are a subset of a uniformly independent $`d`$-tuple there. If $`k`$ requirements use that sample, the allowed volume is $`O(t^k)`$ by linear coordinates. Independence gives $`O(t^{dq})`$.

For a simplex limit, consider one of the assignments, passing to subsequences of assignments and planes as necessary. For each sample use its $`k`$ affine plane equations as coordinates, divide them by $`t`$, and append $`d-k`$ fixed complementary linear coordinates, chosen so the limiting linear system is invertible. All variables lie in fixed bounded boxes; after the substitution the density is bounded by $`O(t^D)`$. In these coordinates the point locations have limits for every fixed argument. A sample with $`k<d`$ almost surely does not limit to any vertex, because its free coordinates have positive dimension and the limiting map is injective in them. A sample with $`k=d`$ limits to its assigned vertex. A limiting hull of full volume must contain all $`m`$ vertices as samples. Thus almost everywhere the event is eventually impossible unless the assignment contains $`m`$ fully constrained samples, one per vertex. Then all remaining samples are unconstrained and, whenever in $`K_j`$ along a subsequence, have limits in the interior of $`T`$ almost everywhere. They eventually lie inside the simplex of the fully constrained samples. Dominated convergence therefore gives $`o(t^D)`$ for the nonsimplex event in every assignment. Boundedly many assignments suffice, proving the lemma. $`\square`$

For the fixed container $`\Delta`$ we also need the boundary analogue. Let $`B(t)`$ denote the probability of the same event with the first sample uniform on a specified facet, the others uniform in $`\Delta`$. Then the nonsimplex contribution is $`o(t^{D-1})`$; configurations where the boundary point is not a vertex also contribute $`o(t^{D-1})`$. To see this, in the preceding proof take $`Q=T=\Delta`$, so the strips are exactly $`\lambda_i\le C' t`$ in barycentric coordinates. The boundary point has one coordinate identically zero. If it is not assigned the strip for this coordinate, all $`D`$ constraints still cost a factor $`O(t)`$ each: its assigned coordinates are independent on the specified facet, as the assigned vertex must belong to that facet (choose the neighborhoods sufficiently small). If it is assigned that strip, only this one constraint is free. A sample with $`k`$ assignments then has $`d-k`$ remaining free coordinates, also for the boundary point. The same bounded-box argument at scale $`t^{D-1}`$ forces $`m`$ fully assigned samples, including the boundary point, and all others interior. This proves the two negligibility statements.

## 3. Corner integrals and the boundary density

Write $`\lambda_1,\ldots,\lambda_m`$ for barycentric coordinates in $`\Delta`$. For $`m`$ ordered points write $`L`$ for the matrix with those coordinates as columns. Their simplex volume equals $`|\det L|`$. The only column-stochastic nonnegative matrices attaining absolute determinant one are permutation matrices, by Hadamard's inequality. Near each such matrix label the columns by their target vertices and write $`r_i=1-\lambda_i(X_i)`$, the sum of its off-diagonal coordinates. Then

```math
 |\det L|=1-\sum_i r_i+O_d\left((\sum_i r_i)^2\right).
 \tag{3}
```

In particular $`|\det L|>1-t`$ forces $`\sum r_i=O_d(t)`$ after relabeling, by compactness followed by (3). In the off-diagonal coordinates each uniform point has constant density $`d!`$, or $`(d-1)!`$ for a facet point with one coordinate suppressed.

For a simplex hull satisfying the event in $`\Delta`$, assign one sample to each vertex. The others have to lie in their simplex, costing a conditional factor $`|\det L|^{n-m}=1+O_n(t)`$. These cases are disjoint up to null sets. Scale all off-diagonal coordinates by $`t`$; the limiting constraint is that the sum of the nonnegative coordinates be less than one, by (3). Bounded convergence together with §2 gives

```math
 \begin{aligned}
 F_\Delta(t)&\sim \frac{(n)_m(d!)^m}{D!}\, t^D=Ct^D,\\
 B(t)&\sim \frac{d(n-1)_d(d-1)!(d!)^d}{(D-1)!}\,t^{D-1}
       =\frac{DC}{n}t^{D-1}.
 \end{aligned} \tag{4}
```

For the second line the facet point has $`d`$ possible vertices; the other $`d`$ are assigned from the remaining $`n-1`$ samples. In particular, conditional on the boundary experiment succeeding, the first sample converges in probability to the set of vertices of its facet.

Let $`o`$ be the centroid of $`\Delta`$. The gauge radius in $`\Delta-o`$ of a uniform point has distribution function $`r^d`$ on $`[0,1]`$, independently of its radial endpoint, which has law $`\tau`$, the equal mixture of uniform facet probabilities. Conditional on the largest of the $`n`$ radii being $`r`$ and on its index, scaling the tuple about $`o`$ by $`1/r`$ gives the boundary experiment. This follows immediately by integrating the radial densities of the other points up to $`r`$. Thus

```math
 F_\Delta(t)=n(1-t)^n\int_0^t\frac{B(u)}{(1-u)^{n+1}}\,du,\qquad
 (1-t)F_\Delta'(t)=n[B(t)-F_\Delta(t)]. \tag{5}
```

Here $`B`$ is continuous on $`(0,1)`$: for a fixed boundary point, scaling the other points about that point scales hull volume by the $`d`$-th power, so any positive volume level has measure zero by polar integration in the joint space of the other points. In particular $`F_\Delta'(t)\sim DCt^{D-1}`$.

## 4. Enclosing position and facet comparison

We record the specific elementary facts of L §§2–3. Put $`K`$ inside a minimum-volume enclosing simplex, affinely normalized to be $`\Delta`$. A minimizer exists by compactness since containing a fixed interior ball while keeping volume bounded forces all vertices to stay bounded. All facet centers of $`\Delta`$ lie in $`K`$: otherwise separate such a center strictly from $`K`$ by an affine $`l`$, negative there and positive on $`K`$. Replacing just $`\lambda_j\ge0`$ by $`\lambda_j+\epsilon l\ge0`$ at that facet lowers volume. Indeed the derivatives at zero of the $`d`$ relative intercepts on the edges from the opposite vertex are the values of $`l`$ at the facet vertices, whose sum is negative.

Thus $`a=1-|K|`$. For $`K`$ sufficiently close to $`\Delta`$ define

```math
 h(x)=\gamma_{K-o}(x-o)-1 \quad(x\in\partial\Delta),\qquad H=\sup h,
```

where $`\gamma`$ is the gauge. Then $`h`$ is nonnegative, convex on each facet, and zero at the facet centers. We have

```math
 a=\int[1-(1+h)^{-d}]\,d\tau
   =(1+O_d(H))\,d\int h\,d\tau \qquad (H\to0). \tag{6}
```

For any symmetric convex $`g`$ in the $`d`$ barycentric coordinates of a facet $`F`$, and $`R=1-d\min_{i\ne j}\lambda_i`$ there ($`F`$ is $`\lambda_j=0`$), L (3) gives

```math
 \mathbb E_F[hg]\ge \mathbb E_F h\,\frac{\mathbb E_F[Rg]}{\mathbb E_F R},
 \qquad \mathbb E_F R=\frac{d-1}{d}. \tag{7}
```

For clarity, center $`g`$ and average $`h`$ over permutations. For sorted decreasing facet coordinates $`x_i`$, the weights $`z_i=i(x_i-x_{i+1})`$, $`x_{d+1}=0`$, are uniform on the probability simplex by an affine change of variables. Conditional on $`R=1-z_d`$, the cumulative sums of the first $`d-1`$ weights divided by $`R`$ are order statistics of independent uniforms, omitting their final sum one. Increasing a partial sum transfers weight from the barycenter of the first $`i+1`$ coordinate vertices to that of the first $`i`$, increasing majorization. Both functions therefore increase in each independent uniform and have nonnegative conditional covariance. The conditional averages are convex in $`R`$ since the conditional point moves linearly outward from the center. The average of $`g`$ is nondecreasing and the average of $`h`$ divided by $`R`$ is nondecreasing since $`h`$ vanishes at the center. Nonnegative covariance under the $`R`$-size-biased law proves (7).

## 5. The deficit on the scale of the tail

We prove (1) by contradiction. If it fails there are a fixed $`\xi>0`$, $`t\downarrow0`$, and nonsimplices $`K`$ depending on $`t`$ for which

```math
 \frac{F_\Delta(t)-F_K(t)}{F_\Delta(t)}
 \ \le\ (1-\xi)\left[1-\left(1-\frac a{bt}\right)_+^D\right].
 \tag{8}
```

In particular $`F_K(t)\ge\xi F_\Delta(t)`$. Normalize affinely, for example by John's ellipsoid, and pass to a Hausdorff limit $`T`$ with interior. By §2 and (4) it is a simplex, and the nonsimplex-hull contribution is $`o(t^D)`$. Minimum enclosing simplices converge to $`T`$ as well: small expansions of $`T`$ contain the bodies, and any subsequential limit contains $`T`$ with volume no larger. Pass to enclosing position as in §4, so $`K\to\Delta`$.

A simplex hull $`S\subset K`$ with $`|S|>(1-t)|K|`$ must exist. Its barycentric coordinates on $`K`$ are all at least $`-t/(1-t)`$: a more negative coordinate adds a pyramid over the corresponding facet with volume exceeding $`|K|-|S|`$. These relaxed coordinate bounds define a simplex of volume $`(1+mt/(1-t))^d|S|`$. By minimality of $`\Delta`$ this proves $`a=O(t)`$. In particular $`|S|\ge1-O(t)`$, so by (3) each vertex of $`\Delta`$ is within $`O(t)`$ of one of $`S`$. Since $`K\supset S`$, $`H=O(t)`$: the support functions differ by $`O(t)`$, and the fixed simplex has positive inradius about $`o`$.

Pass to a subsequence with $`a/t\to A\in[0,\infty)`$. On each facet $`F_j`$ extract locally uniform limits $`h/t\to h_j`$ on its relative interior by boundedness and convexity. Each limit is nonnegative, bounded and convex, vanishing at the facet center $`c_j`$. For $`i\ne j`$ define

```math
 b_{ij}=\lim_{s\uparrow1}h_j((1-s)c_j+s e_i),
```

with $`e_i`$ the $`i`$-th vertex. These finite limits exist by convexity. If $`x\in\operatorname{relint} F_j`$, write $`x=(1-R)c_j+R\sum_{i\ne j}y_i e_i`$ with $`y`$ a probability vector. Convexity along the rays and then across their endpoints at parameter $`R`$ gives

```math
 h_j(x)\le R\sum_{i\ne j} y_i b_{ij}.
```

By symmetry $`\mathbb E_{F_j}R y_i=(d-1)/d^2`$. Therefore (6) and bounded convergence imply

```math
 A=\frac d m\sum_j \mathbb E_{F_j}h_j
 \ \le\ \frac{d-1}{dm}\sum_j\sum_{i\ne j}b_{ij}. \tag{9}
```

For every sequence $`z\in K`$ tending to $`e_i`$,

```math
 \liminf \frac{\lambda_j(z)}t\ge\frac{b_{ij}}m\qquad(j\ne i).
 \tag{10}
```

Indeed put $`x=o+(z-o)/(1-m\lambda_j(z))`$ on the extended plane of $`F_j`$. Although $`x`$ may be outside the facet, the gauge expression defining $`h`$ extends convexly to that plane. Since $`z\in K`$,

```math
 h((1-s)c_j+s x)\le s h(x)\le
 \frac{s\,m\lambda_j(z)}{1-m\lambda_j(z)}.
```

For fixed $`0<s<1`$ the left argument tends to a relative interior point. Divide by $`t`$, pass to the limit, then send $`s\uparrow1`$ to prove (10).

To count the simplex hulls now use the same assignment integral as in §3. The selected columns lie in $`K`$, with density factor $`(1-a)^{-m}=1+o(1)`$; the unused points lie in their simplex with conditional probability between $`(1-t)^{n-m}`$ and one. In off-diagonal coordinates divided by $`t`$, (3) imposes a limiting upper bound $`1+A`$ on their sum, since the determinant threshold is $`(1-a)(1-t)`$. All scaled variables are bounded. By (10) each limiting coordinate is at least $`b_{ij}/m`$. Thus the limsup of the integral is bounded by the volume of the corresponding translated coordinate simplex, using bounded convergence for an upper envelope (or reverse Fatou). Including the negligible nonsimplex term,

```math
 \limsup\frac{F_K(t)}{F_\Delta(t)}
 \ \le\ \left(1+A-\frac1m\sum_{j,i\ne j}b_{ij}\right)_+^D
 \ \le\ (1-A/b)_+^D . \tag{11}
```

This contradicts (8) when $`A>0`$.

## 6. Deficits much smaller than the tail scale

We are left with $`a=o(t)`$ and, by (8) and (11), $`F_K(t)/F_\Delta(t)\to1`$. Necessarily $`H=o(t)`$. To see this, each vertex $`e_i`$ must be within $`o(t)`$ of $`K`$. Otherwise, along a subsequence, the scaled corner integral in §5 omits a fixed positive-volume part of the limiting simplex of nonnegative coordinates of sum less than one: namely impose also that the sum of the $`i`$-th column's off-diagonal coordinates be sufficiently small. This would give a strict loss in (11). Using the inscribed simplex of nearby points, the support-function comparison in §5 gives $`H=o(t)`$.

Set $`s=t+(1-t)a`$. In the experiment in $`\Delta`$ denote by $`L`$ the probability of a hull with volume greater than $`1-s`$ and at least one omitted sample (one in $`\Delta\setminus K`$). Exactly

```math
 F_K(t)=(1-a)^{-n}\,[F_\Delta(s)-L].
 \tag{12}
```

We claim

```math
 L\ge\left(\frac d{d-1}-o(1)\right)n\,a\,B(t). \tag{13}
```

Construct disjoint sufficient events. Choose one omitted index; in radial coordinates let $`x`$ be its boundary endpoint in a facet and integrate the entire omitted interval $`1/(1+h(x))<r\le1`$. Its barycentric coordinates differ from those of $`x`$ by $`O_d(H)`$. The index targets the vertex $`i`$ at which its endpoint has largest barycentric coordinate, and let $`w=1-\max_k\lambda_k(x)`$. We will require $`w<t`$. Thus this largest coordinate is unique. Assign $`d`$ other sample indices, one to each other vertex. Require all their off-diagonal barycentric coordinates to be at least $`H`$. After subtracting $`H`$ from each, require the sum of the $`d^2`$ nonnegative remainders to be less than

```math
 t'-w,\qquad t'=t-C_d(H+t^2),
```

where $`C_d`$ is sufficiently large. The remaining $`n-m`$ samples are required to have all their coordinates at least $`\sqrt t`$. This last event has probability $`1-o(1)`$. All nonomitted samples indeed belong to $`K`$: they lie in the concentric shrinkage of $`\Delta`$ of ratio $`1/(1+H)`$, since their minimum coordinate is at least $`H`$ for small $`t`$. By (3) the assigned simplex has volume greater than $`1-t`$ for sufficiently large $`C_d`$, as its total off-diagonal sum is at most $`t'+O_d(H)`$ and the quadratic error is $`O_d(t^2)`$. These events are disjoint: there is exactly one omitted sample, and the assignments near distinct vertices cannot be confused with each other or with samples in the inner region.

For each endpoint the probability factor for the $`d`$ other assigned samples, summed over their choices, is

```math
 g_{t'}(x)=\frac{(n-1)_d(d!)^d}{(d^2)!}\,(t'-1+\max_k\lambda_k(x))_+^{d^2}.
```

This follows from the volume of the translated $`d^2`$-dimensional simplex. This function is symmetric and convex on each facet. Its facet average is asymptotic to $`B(t)`$ by (4): on each of the $`d`$ disjoint corner regions integrate over the $`d-1`$ off-diagonal facet coordinates with density $`(d-1)!`$, so the full simplex of variables has dimension $`D-1`$, and $`t'/t\to1`$. Moreover $`R\ge1-O_d(t)`$ on its support. Integrating the omitted radial interval, using (7) on each facet and then (6), yields

```math
 \begin{aligned}
 L&\ge(1-o(1))n\,d\int h g_{t'}\,d\tau\\
  &\ge\left(\frac d{d-1}-o(1)\right)n\,a\,B(t).
 \end{aligned}
```

All errors here are relative to the displayed positive leading terms, regardless of how small $`a/t`$ is.

By (4)–(5) we have $`F_\Delta(s)-F_\Delta(t)=(1+o(1))n a B(t)`$, while $`a F_\Delta(s)=o(a B(t))`$. Substituting (13) into (12) and using $`d/(d-1)-1=1/b`$ gives

```math
 F_\Delta(t)-F_K(t)
 \ \ge\ (1-o(1))\,\frac{DC}{b}\,a\,t^{D-1},
```

contradicting (8) also for $`a/t\to0`$. This proves (1).

## 7. Moment comparison

The formula for $`M_p(\Delta)`$ follows from

```math
 M_p(K)=p\int_0^1(1-t)^{p-1}F_K(t)\,dt
```

and (4), using $`p\int_0^1(1-t)^{p-1}t^D\,dt=D!/\prod_{i=1}^D(p+i)`$. For a uniform difference bound fix any small $`\eta>0`$. By (1) and (4), below some fixed $`t_0>0`$ the tail difference is at least

```math
 (1-\eta) C\,[t^D-(t-a/b)_+^D].
```

Extending this comparison integrand to $`[0,1]`$ costs at most $`O_{d,n}(a)(1-t_0)^p`$ after integration with the moment weight, by the mean value theorem. The actual contribution from $`t\ge t_0`$ is a difference of expectations of $`\min(U,1-t_0)^p`$. Its absolute value is at most

```math
 (2p+n)(1-t_0)^{p-1} a .
```

Indeed in enclosing position couple the samples in $`\Delta`$ to those in $`K`$ by resampling each omission independently. The mismatch probability is at most $`na`$; on agreeing tuples the hull volume is at most $`1-a`$, so division by $`1-a`$ changes it by at most $`a`$. The clipped power is Lipschitz with constant $`p(1-t_0)^{p-1}`$ on $`[0,1]`$ by the mean value theorem on either side of the clipping threshold.

The integral of $`t^D-(t-a/b)_+^D`$ with the moment weight is exactly

```math
 \frac{D!}{\prod_{i=1}^D(p+i)}
 \left[1-(1-a/b)^{p+D}\right].
```

The bracket is at least $`1-\exp(-pa/b)`$, comparable at fixed $`d`$ to $`\min(1,pa)`$. Both exponential errors above are uniformly $`o(p^{-D}\min(1,pa))`$ for nonsimplices. Letting $`\eta`$ decrease proves (2).

## 8. Sharpness

Use the polytopes of L §4. In centered barycentric coordinates $`v_i=\lambda_i-1/m`$, take $`K_\epsilon`$ given by

```math
 \left(1-\epsilon\frac{d-1}{m}\right)m\max_i(-v_i)
    +\epsilon d\max_{i<j}(-v_i-v_j)\le1.
```

They lie in $`\Delta`$, have $`h=\epsilon R`$ on all facets, and obey

```math
 1-|K_\epsilon|=b\epsilon+O(\epsilon^2),\qquad
 \alpha(K_\epsilon)=b\epsilon+O(\epsilon^2).
 \tag{14}
```

The first follows from (6). For the second, the barycentric change matrix $`B`$ to a minimizing enclosing simplex tends after relabeling to $`I`$, has column sums one and $`\det B\ge1`$. Each off-diagonal entry is $`\ge-O_d(\epsilon)`$ since $`K_\epsilon`$ contains the shrinkage of ratio $`1/(1+\epsilon)`$. Expanding $`\det B`$ at $`I`$, its linear part is the negative sum of off-diagonal entries. Thus $`\|B-I\|\le O_d(\epsilon+\|B-I\|^2)`$, giving $`O_d(\epsilon)`$. All facet centers belong to $`K_\epsilon`$, so each off-diagonal row sum is nonnegative. The linear part is therefore nonpositive, giving $`\det B=1+O_d(\epsilon^2)`$ as claimed.

If $`\epsilon/t\to z\in(0,\infty)`$, the scaled corner integral in §5 now has the exact limit

```math
 \frac{F_{K_\epsilon}(t)}{F_\Delta(t)}
 \ \longrightarrow\ (1-z)_+^D .
```

Indeed for a point tending to the $`i`$-th vertex with off-diagonal coordinates $`t y_j`$, the radius in $`\Delta`$ is $`1-mt\min_{j\ne i} y_j`$. At its radial endpoint $`R\to1`$. Thus away from equality hyperplanes the condition of membership in $`K_\epsilon`$ converges to $`y_j> z/m`$ for every $`j\ne i`$. The threshold on the sum of the $`D`$ coordinates tends to $`1+bz`$ by (14). Translation by the lower bounds leaves $`1+bz-Dz/m=1-z`$. The argument uses $`\Delta`$ directly, with $`1-|K_\epsilon|`$ for the determinant normalization. Bounded convergence and §2 justify the limit even when $`z\ge1`$.

For $`p\epsilon\to z\in(0,\infty)`$, substitute $`t=u/p`$ in the moment integral. The preceding limit and (4) give

```math
 \frac{M_p(K_\epsilon)}{M_p(\Delta)}
 \longrightarrow \frac{\int_0^\infty e^{-u}(u-z)_+^D\,du}{D!}=e^{-z}.
```

Domination follows from (1), which bounds $`F_{K_\epsilon}(u/p)`$ by $`O((u/p)^D)`$ for small $`u/p`$, and exponentially small weight elsewhere. These limits give equality asymptotically for every positive finite scale ratio in (1)–(2). The zero regimes follow by a diagonal choice with $`z\downarrow0`$, keeping errors $`o(z)`$; the infinite regimes follow immediately from the proved bounds and nonnegativity, for example with a fixed nonsimplex. $`\square`$
