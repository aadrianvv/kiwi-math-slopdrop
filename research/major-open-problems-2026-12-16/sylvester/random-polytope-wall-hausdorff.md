# Hausdorff law for random polytopes at all the corners

This companion gives a local limit with a finite-dimensional integral and a total variation estimate. Let $K$ be a fixed full-dimensional convex polytope in $\mathbb R^d$, $d\ge3$. Use one of the following laws:

* sampling on the boundary, $m=d-1$, with the hypotheses of *Random samples on the boundary of a polytope: flag laws and two limiting regimes*;
* sampling in the body, $m=d$, with density in volume measure having positive finite limits at the vertices.

Both include the corresponding uniform law. Let $Q_n$ be the hull of $n$ independent points or of a Poisson sample of mean $n$. On an empty sample take all distances below to be $\operatorname{diam}K$. Put $b=n^{1/m}$. For a vertex $v$ let $C_v$ be its translated tangent cone at zero. Let $\lambda_v$ be the measure on $\partial C_v$ (boundary model) or $C_v$ (volume model) obtained by using the corresponding density limits at $v$ in $m$-dimensional measure, separately on each incident wall in the boundary model. Let $\Pi_v$ be independent Poisson processes with these intensity measures.

**Theorem.** Jointly in total variation and in all polynomial moments,
$$
 (b\,\operatorname{dist}(v,Q_n))_{v\in\operatorname{vert} K}
 \ \longrightarrow\
 (R_v)_{v\in\operatorname{vert} K},\qquad
 R_v=\operatorname{dist}(0,\overline{\operatorname{conv}}\Pi_v).
 \tag{1}
$$
In particular $b\,d_H(K,Q_n)$ converges to $\max_v R_v$ in the same senses, with positive finite mean and variance in the limit. When the densities are constant in some neighborhoods of the vertices (wall by wall for boundary sampling), the total variation error in (1) is $O(n^{-1/(m-1)})$ in either model. Formula (3) below specifies each vertex law by at most $d$ integrals. In the boundary model these variables converge also jointly in law and moments with the limits in the [flag theorem](random-polytope-wall-fluctuations.md) and its [surface-area](random-polytope-wall-surface.md) and [lower-intrinsic-volume](random-polytope-wall-kubota.md) companions, using **the same** corner processes for $R_v$, the width deficit and the missed volume. They are independent of the limiting Gaussian block and of the positive-dimensional face processes.

[Prochno–Schütt–Sonnleitner–Werner, Proposition 2 and §2](https://arxiv.org/pdf/2404.02870#page=4) give the order of the mean for boundary sampling on a polytope and precise asymptotics for polygons, and discuss earlier work, including Bräker–Hsing–Bingham in the plane and Bárány's order estimate for interior sampling. We are treating fixed polytopes in higher dimensions and not making a planar priority claim.

### 1. Localization and the integral formula

Work at one vertex; omit $v$ from notation. Use the scaled data $b(x-v)$ for finite samples. In either the limit or the finite model let $r$ be the distance to the closed hull of the data. With nonempty data it is positive almost surely: a fixed unit functional strictly positive on $C\setminus\{0\}$ is bounded below there by $c|x|$, and there is almost surely a positive distance to the nearest sample point. If $z_*$ is the nearest hull point, $u=z_*/r$ satisfies $u\cdot x\ge r$ on all data by convex projection. In the infinite process, $u\cdot e>0$ for every unit extreme ray generator $e$ of $C$: almost surely there are points arbitrarily far along and arbitrarily close to each ray, by infinite mass of each fixed-width tube along it in the cone or one of its incident walls. Use a countable sequence of widths. In particular $u\cdot x\ge c(u)|x|$ on $C$.

Say that localization at radius $S$ succeeds if there are data and
$$
 \min_e u\cdot e > 2r/S.
 \tag{2}
$$
Then the closed lower cap $\{x\in C:u\cdot x\le r\}$ is contained in the ball of radius $S/2$, by expanding along unit generators. The nearest point is a convex combination of contact points in that ball. For the infinite process, to see the last statement directly, in a sequence of convex combinations tending to $z_*$ the mean slack $u\cdot x-r$ tends to zero. At large distances the slack dominates a positive multiple of $|x|$, and in bounded sets only finitely many points occur. Thus noncontact points make vanishing contributions. Conversely a solution to the nearest-point problem using just points in the radius-$S$ ball and satisfying (2) is also the global solution: every further point of $C$ lies strictly on the occupied side. Thus success and its output can be tested using this bounded window.

The limiting nearest point lies in the relative interior of a unique simplex of contact points, with $1\le k\le d$ vertices. Indeed by the preceding argument its supporting plane contains a finite set and yields some such affinely independent tuple by minimality of a convex representation. The plane normal and level are determined by the tuple as the normalized projection of zero onto its affine span and the norm of that projection. Almost surely there is no further contact: for a fixed tuple this plane, not through zero, has zero intensity in the cone and on every wall, so use factorial integration or condition in bounded windows. The same assertion holds on successful configurations in the finite models when $S\le\eta b$ for a fixed sufficiently small $\eta$, so that the localization balls lie in conical neighborhoods. For a tuple $\mathbf x=(x_1,\ldots,x_k)$, write $z=z(\mathbf x)$ for the projection of zero onto its affine span. Call it admissible if the tuple is affinely independent, $z\ne0$ lies in the relative interior of its simplex and $u=z/|z|$ is strictly positive on all generators. Put $A(\mathbf x)=\{x\in C:u\cdot x<|z|\}$. The Poisson factorial moment formula therefore gives
$$
 \Pr(R_v>t)=\sum_{k=1}^d\frac1{k!}
 \int_{\mathbf x\ {\rm admissible},\,|z|>t}
 e^{-\lambda_v(A(\mathbf x))}\ d\lambda_v^{\otimes k}(\mathbf x).
 \tag{3}
$$
Indeed the successful tuple is unique up to permutations; conversely emptiness of that cap makes $z$ the nearest point. Each $R_v$ has unbounded support by excluding all points from a large ball and using the fixed positive functional. It has upper tail $C e^{-c t^m}$ by the nearest sampled point. The same upper bound holds for the scaled finite distances uniformly, first up to $c_K b$ by local mass and then by monotonicity and the deterministic diameter bound. The Hausdorff assertion follows since distance to a nonempty convex set is convex and its maximum on $K$ occurs at a vertex.

### 2. A localization error without a logarithmic loss

For $S\ge1$ in the limit model, or $1\le S\le \eta b$ in the finite models with fixed sufficiently small $\eta$, the failure probability in (2) is $O(S^{-m/(m-1)})$. The probability of $r>c_0 S$ is exponentially small in $S^m$ for any small fixed $c_0>0$; also account separately for an empty sample. On $h\le r<2h$, $h\le c_0 S$, failure means $u\cdot e\le 4h/S$ on some ray. Then there are no points within distance $h/4$ of the segment along that ray with parameters in $[S/16,S/8]$, as their scalar products would be less than $h$. This tube has intensity at least $c S h^{m-1}$, using inside the cone (or an incident wall) a parallelepiped spanned by the ray and $m-1$ further independent directions in that cone (wall). For the finite models this is scaled expected count, by local density lower bounds. Yet there must also be a sample point within distance $C h$ of zero by the fixed positive functional used above, since $r<2h$. The two regions are disjoint if $c_0$ is small enough. By independence for Poisson data, or by exposing the close point and excluding the remaining $n-1$ points from the tube, the probability costs at most
$$
 C h^m \exp(-c S h^{m-1}).
$$
A finite ray union and summation over dyadic $h$ give the claimed bound: substituting $a=h S^{1/(m-1)}$ leaves a uniformly bounded geometric-grid sum of $a^m e^{-c a^{m-1}}$.

For any fixed $S$, the finite processes at the finitely many vertices in these windows converge jointly in total variation to the independent limit processes. This is $L^1$ intensity convergence for Poisson samples; for a fixed size the total union mass is $O_S(1/n)$, so the binomial count is within $o(1)$ in total variation of Poisson, with identical conditional locations. Applying the window rule and then increasing $S$ proves (1), and the uniform tails give moment convergence. The same bounded-window approximation, outputting zero on failure, joins the boundary law with the other statistics by the bounded-local-data result of §3 of the surface-area companion and the joint tube coupling of the lower-volume companion: the error tends to zero in every fixed $L^p$ by the tail bound and the failure probability, since on success the output is exact.

### 3. Total variation rate for locally constant laws

Take $S=\eta b$ with $\eta$ so small that the windows are disjoint, the physical neighborhoods are exactly conical, the density is constant as specified there, and their total probability mass is at most $1/2$. In the Poisson case the successful laws now agree exactly, proving the rate by §2. For the binomial case, restrict the product of the tuple integrals (3) to successful tuples (2) at every vertex, imposing any Borel condition on the vector of their distances. If $J$ is the total tuple size and $\Lambda=\sum_v\lambda_v(A_v)$ the total open-cap intensity, the binomial measure in this integral has the additional factor
$$
 \frac{(n)_J}{n^J}(1-\Lambda/n)^{n-J}e^\Lambda .
$$
This follows by selecting the distinct anchors and excluding all other points from the disjoint caps; no condition outside the windows is needed. The factor differs from 1 by at most $C(1+\Lambda)^2/n$ since $J$ is bounded, $\Lambda/n\le1/2$, and $0\le1-(1-\Lambda/n)^n e^\Lambda\le C\Lambda^2/n$. The integral of $(1+\Lambda)^2$ is bounded independently of $S$: replace $e^{-\Lambda}$ by $C e^{-\Lambda/2}$ and use (3) for the half-intensity processes at cost $2^J$. Thus the successful laws differ on any test set by $O(1/n)$. Adding the failure probabilities from §2 proves the stated rate. $\square$
