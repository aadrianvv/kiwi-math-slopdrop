> **ID:** `R205` · **Category:** Structural follow-up to an externally posed problem
> **Field:** Discrete geometry and tilings · **Original problem reference:** [Kolountzakis–Révész (2002), §0](https://arxiv.org/pdf/math/0204086v1#page=1)
> **Verification Status:** ⬜ No Lean verification or computational proof
> **Second Theorem:** [The converse for zonotopes](ZONOTOPES.md)
> **Scope & Prior-Work Credit:** [Gorbachev](https://doi.org/10.5281/zenodo.25132558) reported the earlier regular-octagon counterexample and announced the planar polygon extension. [Kolountzakis–Révész](https://arxiv.org/pdf/math/0204086v1#page=3) proved that translational tiling implies equality. This entry concerns generic strictness and the zonotope converse in dimensions at least three, **not** the first disproof.
> **Epistemic Status:** Proposed AI-assisted proof, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED (AI full read) · [report](../../../review/reports/r205.md)

---

# Generic strictness in the convex Turán problem and the converse for zonotopes

## The results and their scope

For a full-dimensional compact convex body $`K=-K\subset\mathbb R^d`$, put $`U_K=\operatorname{int}(2K)`$ and let $`|K|`$ denote Lebesgue volume. The continuous Turán constant is

```math
 T(U_K)=\sup\left\{\int_{\mathbb R^d} f(x)\,dx:
 f\text{ continuous and positive definite},\quad
 f(0)=1,\ \operatorname{supp}f\subset U_K\right\}.
```

Positive definite means that each matrix $`(f(x_i-x_j))_{i,j}`$ is positive semidefinite. One may take real even functions by averaging with the reflection. Allowing support in $`2K`$ gives the same supremum: if $`0<s<1`$, then $`f(x/s)`$ has support inside $`U_K`$ and integral $`s^d\int f`$. The normalized autocorrelation $`1_K*1_{-K}/|K|`$ therefore gives

```math
 T(U_K)\ge |K|=2^{-d}|U_K|.
```

The classical question [1, 2] asks whether equality always holds.

**Prior disproof.** [D. V. Gorbachev, *The regular octagon is not a Turán body* (12 December 2026)](https://doi.org/10.5281/zenodo.25132558) gives an earlier continuous regular-octagon counterexample. His [closing remark, p. 5](https://zenodo.org/records/25132558/files/turan_octagon.pdf?download=1#page=5) also announces strictness for every centrally symmetric polygon with at least eight vertices. We claim no priority for either planar statement. The results here concern two further questions in higher dimensions.

**Theorem A (generic strictness).** For each $`d\ge3`$, the bodies satisfying $`T(U_K)>|K|`$ form an open dense set in the Hausdorff topology of origin-symmetric convex bodies. Such polytopes are dense, and so are such real-analytic bodies with everywhere positive curvature. Consequently the equality class is closed and nowhere dense.

**Theorem B (zonotope converse).** For $`d\ge3`$, if $`K`$ is a full-dimensional origin-symmetric zonotope and $`T(U_K)=|K|`$, then $`K`$ tiles space by translations. The reverse implication holds for all translational tiles by [Kolountzakis–Révész, Corollary 1](https://arxiv.org/pdf/math/0204086v1#page=3). See the [separate proof of Theorem B](ZONOTOPES.md).

Theorem B is not a classification of all equality cases. For example, the Euclidean ball has equality without tiling in these dimensions [2, §6.6]. The strict Delsarte result of [2, Theorem 6.4] does not imply strictness for the smaller Turán constant.

## Proof of Theorem A

We cut a cap into a facet using the graph of a sum of univariate piecewise-linear functions. A local Fourier calculation handles the resulting vertices, which need not be simple.

## 1. A cluster criterion

Use $`z_y(\xi)=e^{-2\pi i y\cdot\xi}`$ and $`g=\widehat{1_K}`$ with that Fourier convention. For a polytope $`K`$ take a vector $`\omega`$ not orthogonal to the direction space of any positive-dimensional face, including $`K`$. Call such a direction generic; it suffices to avoid the finitely many edge-orthogonal hyperplanes. There are coefficients $`a_v(u)`$ continuous for $`u`$ near $`\omega`$ such that

```math
R^d g(Ru)=\sum_{v\in V}a_v(u)z_v(Ru),\qquad R>0, \tag{1}
```

where $`V`$ is the vertex set. In fact for any smooth amplitude $`b`$,

```math
R^d\int_K b(x) z_x(Ru)\,dx
=\sum_{v\in V} b(v)a_v(u)z_v(Ru)+O_b(R^{-1}). \tag{2}
```

To see this, on each positive-dimensional face $`F`$ let $`u_F`$ be the orthogonal projection onto its direction space and put $`h_F=u_F/|u_F|^2`$. The tangential derivative of the exponential along $`h_F`$ is $`-2\pi i R`$ times itself. Integrating by parts on $`F`$ replaces an integral by $`(-2\pi i R)^{-1}`$ times a sum of boundary integrals with coefficients $`h_F\cdot\nu`$ (outward conormals), minus the integral with amplitude differentiated along $`h_F`$ inside the same brackets. Iterate until a vertex is reached or $`d+1`$ steps have occurred. Exactly $`d`$ boundary steps and no derivatives give the terms in (2), and all other terms are $`O_b(R^{-1})`$ after multiplication by $`R^d`$. For $`b=1`$ there is no remainder. Coefficients are continuous near $`\omega`$ by the choice of direction; reflection gives $`a_{-v}(u)=\overline{a_v(u)}`$, since all $`d`$ conormals change sign and the remaining phase is $`(-2\pi i)^{-d}`$.

Say that $`v,w\in V`$ are cofacial when they belong to a common facet, allowing $`v=w`$. Suppose a set $`S\subset V`$ of size $`L`$ has the following properties:
* each $`v\in S`$ has at most $`D`$ cofacial vertices $`w`$;
* the sums $`v+w`$ for these ordered pairs occur at most twice, and all pairwise differences of these sums are in $`\operatorname{int}(2K)`$;
* at some generic $`\omega`$, $`a_v=a_v(\omega)\ne0`$ for $`v\in S`$ and $`|a_w|\le2|a_v|`$ for each indicated pair.

**Claim.** If $`L\ge32D`$, then $`T(U_K)>|K|`$.

Put $`A=\sum_{w\in V} a_w z_w`$ and $`H=\sum_{v\in S} z_v/\overline{a_v}`$. A frequency $`v-u`$ is on $`\partial(2K)`$ exactly when $`v`$ and $`-u`$ lie on a common supporting hyperplane, equivalently in a common facet. Thus

```math
H\overline A=L+B+I,\qquad
B=\sum_{\substack{v\in S,\ w\in V\\v,w\ {\rm cofacial}}}
\frac{\overline{a_{-w}}}{\overline{a_v}} z_{v+w}
```

and $`I`$ has only nonzero interior frequencies. With $`\mathcal M`$ denoting the constant term after grouping identical frequencies,

```math
\mathcal M|B|^2\le 2\cdot 4DL\le L^2/4.
```

Since all frequencies of $`|B|^2`$ lie strictly inside $`2K`$, the real polynomial

```math
P=\left|1+\frac BL\right|^2-\frac2L\operatorname{Re}(H\overline A)+\frac18
=-\frac78+\frac{|B|^2}{L^2}-\frac2L\operatorname{Re} I
```

has only interior frequencies and $`\mathcal M P\le-5/8`$. Where $`P<0`$ one has $`|A|>L/(16\|H\|_\infty)`$. By (1) and continuity, for suitably small fixed $`\delta>0`$ this gives

```math
|\xi-R\omega|\le\delta R,\ P(\xi)<0
\quad\Longrightarrow\quad |g(\xi)|\ge cR^{-d} \tag{3}
```

with a constant $`c>0`$.

For completeness here is the perturbation in arbitrary dimension. Let $`W`$ be a nonnegative nonzero Schwartz function of compact Fourier support, for instance the squared modulus of the transform of a nonzero smooth compactly supported function. Choose $`\eta>0`$ small enough that $`[-\eta,\eta]^d\subset\operatorname{int}(2K)`$. Put

```math
w_0(\xi)=\prod_{j=1}^d
\left(\operatorname{sinc}(\eta\xi_j)^2+\operatorname{sinc}(\eta\xi_j-1/2)^2\right),
\qquad \operatorname{sinc}(t)=\frac{\sin\pi t}{\pi t}
```

with the continuous extension at zero. This integrable function has Fourier support in that cube and satisfies $`w_0(\xi)\gg_\eta(1+|\xi|)^{-2d}`$. Set

```math
G_R=w_0+P(\xi)W((\xi-R\omega)/\sqrt R),\qquad
F_R=|g|^2+R^{-2d-1}G_R.
```

For large $`R`$, $`G_R`$ has Fourier support in $`\operatorname{int}(2K)`$ since the rescaled window has Fourier support shrinking to zero. The same fact gives

```math
\int G_R=\int w_0+R^{d/2}(\mathcal M P)\int W<0,
\qquad G_R(0)\to w_0(0)>0.
```

In the cone window of (3), $`F_R`$ is nonnegative: where $`P<0`$, (3) gives a lower bound of order $`R^{-2d}`$ for the first term while the perturbation is $`O(R^{-2d-1})`$. Where $`P\ge0`$ both terms are nonnegative. Outside, $`D'=|\xi-R\omega|>\delta R`$ implies $`1+|\xi|\ll_{\omega,\delta} D'`$, so

```math
W((\xi-R\omega)/\sqrt R)
\ll R^{3d}(D')^{-6d}\ll_{\omega,\delta}R^{-d}w_0(\xi).
```

Hence $`G_R\ge0`$ there for all sufficiently large $`R`$.

The inverse transform $`f_R`$ of the even part of $`F_R`$ is continuous, real, positive definite, and supported in $`2K`$. It satisfies $`0<f_R(0)=\int F_R<|K|`$ by Plancherel, and $`\int f_R=F_R(0)>|K|^2`$. Normalize by $`f_R(0)`$ and shrink the support by dilation sufficiently close to one. This proves the claim.

## 2. Implanting a cap

Start with any origin-symmetric polytope $`K_0`$ with nonempty interior. It suffices to find a polytope $`K`$ satisfying the claim and

```math
(1-\varepsilon)K_0\subset K\subset K_0
```

for arbitrarily small $`0<\varepsilon<1/2`$. Choose a facet and rotate coordinates so that it lies in the supporting plane $`x_d=h`$, $`h>0`$. Choose $`p=(p',h)`$ in its relative interior. Write $`x=(x',x_d)`$, and set

```math
D=3^{d-1},\qquad L=32D.
```

Choose a small slope parameter $`\lambda>0`$ and a mesh size $`\tau>0`$. Define a continuous convex even function $`\psi`$ on the line by $`\psi(0)=0`$ and successive slopes

```math
p_l=\frac{\lambda}{L+5-l}\qquad
(l=0,1,\ldots,L+4)
```

on the positive cells $`(l\tau,(l+1)\tau)`$, extending the last slope to infinity. In particular $`0\le\psi(t)\le\lambda|t|`$, and at every positive interior knot used below,

```math
\frac1{p_{l-1}}-\frac1{p_l}=\frac1\lambda. \tag{4}
```

Let $`\Phi(y)=\sum_{i=1}^{d-1}\psi(y_i)`$. Cut $`K_0`$ by

```math
x_d\le h-\Phi(x'-p')
```

and by the reflected inequality $`-x_d\le h-\Phi(-x'-p')`$. These are finitely many linear inequalities, so the resulting $`K`$ is a centrally symmetric polytope. Taking $`\lambda`$ small ensures that both $`\Phi(x'-p')`$ and $`\Phi(-x'-p')`$ are at most $`\varepsilon h`$ throughout $`K_0`$, independently of $`\tau`$. The required inclusions follow.

For positive integer tuples $`l=(l_1,\ldots,l_{d-1})`$ put

```math
v(l)=\big(p'+\tau l,\ h-\Phi(\tau l)\big).
```

Select the $`L`$ points

```math
S=\{v(j,2,\ldots,2):2\le j\le L+1\}.
```

We verify the exact geometry of their facets.

For $`\tau`$ sufficiently small the graph over the entire box $`[\tau,(L+2)\tau]^{d-1}`$ lies near $`p`$, strictly below $`x_d=h`$ and strictly inside all the other constraints of $`K_0`$. This uses the relative interior choice of $`p`$ and $`\Phi(\tau l)>0`$ on this box. The reflected cut is strictly inactive there as well, since $`x_d`$ is positive and $`\Phi(-x'-p')\le\varepsilon h`$. Every selected point is a vertex: the active graph pieces have normals spanning $`\mathbb R^d`$, because independently choosing the left or right slope in each coordinate yields all horizontal coordinate directions by subtraction, as well as a normal with nonzero last component.

Every facet incident to a selected vertex belongs to one of these graph pieces. Each such piece agrees with the graph exactly on the corresponding closed cell of side $`\tau`$ in each coordinate: equality in the sum of supporting-line inequalities for $`\psi`$ forces equality in each coordinate, and successive slopes strictly increase at the finite knots in question. All these cells lie in the stated box, so none is truncated by any other constraint. Thus the vertices cofacial with $`v(l)\in S`$ are precisely the $`v(k)`$ with $`|k_i-l_i|\le1`$ for every coordinate. In particular there are $`D`$ of them. This argument allows the $`2^{d-1}`$ incident facets of a general grid vertex and uses no simplicial or simplicity hypothesis.

Each sum $`v(l)+v(k)`$ occurs at most twice among the specified ordered pairs. Its first $`d-1`$ coordinates determine $`l_i+k_i`$ for all $`i`$. For $`i>1`$ this fixes $`k_i`$ because $`l_i=2`$. In the first coordinate, $`|l_1-k_1|\le1`$ leaves at most two ordered possibilities. Finally all these vertices tend to $`p`$ as $`\tau\downarrow0`$, so all pairwise differences of the sums tend to zero uniformly over the finite list. They belong to $`\operatorname{int}(2K)`$ for small enough $`\tau`$, because $`K`$ contains the fixed body $`(1-\varepsilon)K_0`$.

## 3. Comparable coefficients without simple vertices

It remains to check the last hypothesis of §1. We claim that for $`u=(u',1)`$ generic and sufficiently close to the vertical vector, at all the indicated grid vertices

```math
a_{v(l)}(u)=
-\frac1{(2\pi i)^d}
\prod_{i=1}^{d-1}\left(\frac1{p_{l_i-1}-u_i}-\frac1{p_{l_i}-u_i}\right). \tag{5}
```

Indeed, localize (2) to one vertex by a smooth product cutoff, equal to one there, meeting no other vertices. In the coordinates $`y=x'-p'`$ and $`x_d`$, choose its horizontal factors supported on small intervals about $`\tau l_i`$, containing only that kink, and its vertical factor equal to one on a neighborhood of all corresponding graph heights. This is possible since only the upper graph is active near that vertex. Integration first in the vertical variable up to the graph gives the endpoint exponential times $`-1/(2\pi i R)`$, up to a rapidly decreasing error, by repeated integration by parts on the smooth cutoff away from the endpoint. Apart from a constant phase the remaining integral factors over $`i`$, with phase $`2\pi R(\psi(y_i)-u_i y_i)`$. On the two sides of the kink the respective slopes are $`p_{l_i-1}-u_i`$ and $`p_{l_i}-u_i`$, nonzero for sufficiently small $`u'`$. Each one-dimensional integral is its exponential at the kink times

```math
\frac1{2\pi i R}\left(\frac1{p_{l_i-1}-u_i}-\frac1{p_{l_i}-u_i}\right)
```

up to a rapidly decreasing error by the same calculation. The total phase is $`z_{v(l)}(Ru)`$. Comparing with (2) proves (5).

The right side of (5) tends to the **same nonzero number** at every vertex in our finite patch as $`u'\to0`$, by (4). The vertical direction itself might be nongeneric elsewhere on $`K`$, but generic directions $`(u',1)`$ are dense near it. Fix one sufficiently close to ensure all the required coefficient ratios are at most two. The cluster criterion now gives $`T(U_K)>|K|`$.

## 4. Topology and smoothing

Origin-symmetric polytopes are dense among origin-symmetric convex bodies, for instance by taking convex hulls of finite symmetric nets. Sections 2 and 3 therefore give density of the strict inequality.

For openness, a normalized witness with support compactly inside $`U_K`$ and integral greater than $`|K|`$ still works for every sufficiently close origin-symmetric convex body. Indeed if $`K`$ contains a ball about zero, Hausdorff closeness implies inclusion between arbitrarily close inner and outer homothets of $`K`$ by comparing support functions. This keeps the witness's support inside the new open double body, while the volumes converge to $`|K|`$.

Finally each origin-symmetric polytope $`\{x:|\ell_j(x)|\le1,\ 1\le j\le m\}`$ can be approximated by

```math
\left\{x:\sum_{j=1}^m\ell_j(x)^{2r}+(\rho|x|)^{2r}\le1\right\},
```

where $`\rho>0`$ is fixed so that $`\rho|x|\le1`$ on the polytope, and $`r\to\infty`$ through integers. These bodies lie between the polytope and its homothet of factor $`(m+1)^{-1/(2r)}`$. Their defining polynomial has positive definite Hessian off zero and nonzero gradient on the level surface, so their boundaries are real analytic with positive principal curvatures. Openness proves the final assertion. $`\square`$

## Sources

1. M. N. Kolountzakis and Sz. Gy. Révész, [On a problem of Turán about positive definite functions](https://arxiv.org/pdf/math/0204086v1#page=1), §0.
2. M. N. Kolountzakis, N. Lev and M. Matolcsi, [The Turán and Delsarte problems and their duals](https://arxiv.org/pdf/2510.10172v1#page=2), §1 and §§6.5–6.6.
