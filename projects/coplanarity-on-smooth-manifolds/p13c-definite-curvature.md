# The exact coplanarity bound at a point of definite curvature

**Proposed theorem, 12 December 2026.** Let $m\ge2$. Suppose $F$ is real and $C^2$ near the origin in $\mathbb R^m$, with definite Hessian there, and $G$ is real and continuous. Every neighbourhood of the graph point over zero in
$$
\{(x,F(x),G(x))\}\subset\mathbb R^{m+2}
$$
contains **$2m+1$ distinct points of one affine two-plane**. This is sharp even for polynomial graphs with $F(x)=|x|^2$.

Thus in the local setting of [Green, Problem 73](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=35), the sharp guarantee in ambient dimension $n$ at a point admitting a definite scalar second fundamental form is $2n-3$. The construction gives the unrestricted upper bound $f(n,2)\le 2n-3$ for $n\ge4$. For an unrestricted smooth graph, a positive or negative definite scalar Hessian on a $k$-dimensional slice gives $2k+1$ points when $k\ge2$. If the Hessian of $F$ is singular everywhere in a chart, the constant-rank argument in [Section 2 of the five-point proof](supporting/extremal/PROOF.md#2-two-elementary-reductions) gives infinitely many coplanar points. Otherwise a nonsingular Hessian has at least $\lceil m/2\rceil$ eigenvalues of one sign. In particular
$$
2\lceil(n-2)/2\rceil+1\le f(n,2)\le 2n-3\qquad(n\ge5).
$$
For $n=5,6$ the [separate six-point argument](p13a-six-points.md) gives a stronger lower bound.

The starting points are [Sarkar's star-shaped sections](https://arxiv.org/abs/2610.14032), our [seven-point disk-bundle construction](supporting/geometry-next/seven-definite.md), and its [upper example](supporting/geometry-next/seven-upper.md). The obstacle to just repeating the finite cyclic argument is that $2m+1$ need not be prime. A homotopy from discrete to continuous sampling restores the full circle action and gives an integer degree of absolute value $2\cdot m!$ (twice the factorial of $m$).

## 1. Sampling on a disk bundle

Subtract the affine tangent of $F$, change its sign and the input coordinates if necessary, and apply $F(x)\mapsto r^{-2}F(rx)$ for small $r>0$, with $G(x)\mapsto G(rx)$. These are invertible affine changes of graph coordinates. We may assume $F(0)=0$, $dF(0)=0$ and $F$ is as close to $|x|^2$ in $C^2$ on the closed ball of radius three as needed. By taking $r$ small we work inside any specified neighbourhood.

Put $N=2m+1$. The parameter manifold is the closed unit disk bundle
$$
M=\{(u,w):|u|=1,\ u\cdot w=0,\ |w|\le1\}
$$
of $TS^{m-1}$. Write $s=|w|$ and, for $s>0$, $v=w/s$. In the plane $x=tu+zv$ take samples on
$$
s F(tu+zv)=(1-s)z+s^2. \tag{1}
$$

For $0\le s\le1/2$ use $t_j=j/(8m)$, $-m\le j\le m$, and solve for $-1\le z_j\le1/4$. For the model $F=|x|^2$ the left minus right side is positive at $-1$, negative at $1/4$, and has derivative in $z$ at most $-1/4$ throughout. These strict endpoint signs and strict decrease persist uniformly after perturbation. As $s\to0$, $z_j\to0$ uniformly, so the points extend continuously as $t_j u$. For $s>0$ the lower graph is strictly convex in $t$, by implicit differentiation.

For $1/2\le s\le1$ the left minus right side cuts out a strictly convex oval about zero. It is negative at zero and positive on the radius-three circle. Use the unique radial root in directions $u\sin\theta-v\cos\theta$. At $s=1/2$ the angles of the previous samples are strictly increasing in $(-\pi/2,\pi/2)$, as follows for the model from $z=1/2-\sqrt{3/4-t^2}$ and persists by compactness. Interpolate the angles linearly from these values to $2\pi j/N$ at $s=1$. This keeps the cyclic order and distinctness. Write $x_j=t_j u+z_j v$ for the resulting samples, using their actual coordinates at each stage.

Set $k_j=(1-s)F(x_j)+s z_j$, extending at $s=0$ by $F(t_j u)$. When $s>0$, (1) makes $k_j$ affine in $z_j$ with positive slope. The pairs $(t_j,k_j)$ are in strict convex position in cyclic order for every parameter, including $s=0$.

Fit $G(x_j)$ by a linear combination of $1,t_j,k_j$ matching its discrete modes $0,\pm1$ in the index $j$. This is a nonsingular three-by-three linear system. Indeed a nonzero affine function on cyclically ordered vertices in strict convex position is nonzero somewhere and changes sign at most twice after zeros are omitted. A first-degree trigonometric polynomial can have those same strict signs at all nonzero samples, by drawing a chord of the regular $N$-gon's circumcircle between the two gaps separating opposite signs, or using a constant for one sign. The dot product is positive. Thus such an affine function cannot have all three modes zero.

Let $h_j$ be the residual. Define the continuous map
$$
\Phi:M\to\mathbb C^{m-1},\qquad
\Phi_l=N^{-1}\sum_{j=-m}^m h_j e^{-2\pi i l j/N},\quad 2\le l\le m .
$$
A zero gives $h_j=0$ for all $j$ by Fourier inversion. At $s>0$, $F,G$ are then affine functions of the two plane coordinates at the samples. At $s=0$ the inputs lie on a line and $G$ is affine in $t,F$, also giving coplanarity. It remains to force a zero.

## 2. Passing from the polygon to the circle

The boundary is the orthonormal frame manifold $V_2(\mathbb R^m)$. Write $X(\theta)=t(\theta)u+z(\theta)v$ for the radial point on $F=1$ in direction $u\sin\theta-v\cos\theta$. Here $k=z$. On this boundary replace the equally weighted angular measure on the $N$ samples by
$$
\mu_\lambda=(1-\lambda)N^{-1}\sum_{j=-m}^m\delta_{2\pi j/N}+\lambda\,d\theta/(2\pi),
\qquad 0\le\lambda\le1.
$$
Fit $G(X)$ by $a+bt+cz$ by equating the integrals of the data and the fit against $1,\cos\theta,\sin\theta$ for this measure. Define the new map by integrating the residual against $e^{-il\theta}$ for $2\le l\le m$ with the same measure.

For $\lambda>0$ any nonzero affine function on the oval has at most two zeros and its signs can be matched on the entire circle by a constant or a first-degree trigonometric polynomial. Its product integral with that polynomial is strictly positive by full support. This proves invertibility, so the maps form a continuous homotopy beginning with the boundary restriction of $\Phi$.

Suppose there are no $N$ coplanar points in the chosen neighbourhood. Then the homotopy has no zero. Indeed at any zero with $\lambda>0$ the real residual would be orthogonal to every trigonometric polynomial of degree at most $m$. If it had fewer than $N$ zeros, its sign changes would occur at $2a\le2m$ angles $\theta_i$. Up to a global sign the product
$$
\prod_{i=1}^{2a}\sin((\theta-\theta_i)/2)
$$
is a trigonometric polynomial of degree at most $m$ agreeing in sign wherever the residual is nonzero. Its product integral with the residual would be positive. Thus at least $N$ distinct zeros occur, and their lifts are coplanar because $F=1$ and $G$ equals the affine fit.

Normalize the nonzero maps to the sphere $S^{2m-3}$. At $\lambda=1$ the resulting map $g$ on frames satisfies
$$
g_l(u\cos\alpha+v\sin\alpha,-u\sin\alpha+v\cos\alpha)
=e^{il\alpha} g_l(u,v),\qquad 2\le l\le m .
$$
In fact the boundary curve is shifted in angle by $\alpha$, the fitting space is unchanged and the continuous angular measure is invariant. Since $g$ is homotopic to the restriction of a map on $M$, its degree on the oriented boundary, summed over components, must vanish by the boundary fundamental class.

## 3. The degree cannot vanish

Consider the equivariant map to the ordinary scalar sphere
$$
p(u,v)=\frac{(u_j-i v_j)_{j=1}^{m-1}}{\|(u_j-i v_j)_{j=1}^{m-1}\|}.
$$
The denominator is nonzero by independence. For $m\ge3$ its degree has absolute value two. To see this, the frame corresponds to $Z=(u-iv)/\sqrt2$ on the unit sphere with $\sum_{j=1}^m Z_j^2=0$. Given a target unit vector $a$ with $\sum a_j^2\ne0$, its two preimages are positive normalizations of
$$
(a,\pm\sqrt{-\textstyle\sum a_j^2}).
$$
The two local inverses are smooth. Reflection of the last real coordinate interchanges the sheets and preserves the boundary orientation, since it acts on both base and tangent fibres of $M$ by the same orthogonal change and hence preserves total orientation. The local degrees agree. This reasoning also applies to the two boundary components for $m=2$, with their induced orientations.

Compose $p$ with the normalized coordinate powers
$$
(a_1,\dots,a_{m-1})\mapsto
\frac{(a_1^2,a_2^3,\ldots,a_{m-1}^{m})}{\|(a_1^2,a_2^3,\ldots,a_{m-1}^{m})\|}.
$$
Their degree is $2\cdot3\cdots m=m!$, by the local degree at zero of the holomorphic coordinate power map. A small regular value with all coordinates nonzero has precisely that many preimages, each of positive sign.

This composite and $g$ have the same circle equivariance. They are equivariantly homotopic. Indeed the action on frames is free with quotient the oriented two-plane Grassmannian, a compact smooth manifold of dimension $2m-4$. Equivariant maps are sections of its associated sphere bundle with the indicated weights. Over a triangulation of the base, extend a homotopy of the two sections successively over the cells. On a $d$-cell the bundle is trivial and the prescribed maps on the ends and the sides of the cylinder give a map from $S^d$ to $S^{2m-3}$. This extends since $0\le d\le2m-4$, using path connectivity at $d=0$. This proves the claimed homotopy.

The total degree of $g$ therefore has absolute value $2\cdot m!$, contradicting vanishing and proving the lower bound.

## 4. A matching local example

Put $F=|x|^2$. We choose a real polynomial $G$ of degree at most $N=2m+1$. Two requirements suffice.

1. On every two-dimensional linear subspace, at least one of the harmonics of order $j$ of $D^jG(0)[e(\theta)^j]$, $2\le j\le m$, is nonzero. Here $e(\theta)$ parametrizes the unit circle in that subspace and the power inside brackets denotes repeated arguments. This is a nonempty open condition by compactness of the frame manifold. It holds for $\sum_{j=2}^m x_j^j$ since a two-plane cannot have all coordinates $2,\ldots,m$ identically zero, and the $j$-th power of a nonzero first harmonic has nonzero $j$-th harmonic.
2. For every $|u|=1$ and $w\perp u$, define
$$
\psi_w(t)=\frac{2t^2}{1+\sqrt{1-4|w|^2t^2}},\qquad \gamma_{u,w}(t)=tu+w\psi_w(t).
$$
The Taylor polynomial through order $N$ of $G(\gamma_{u,w}(t))$ at zero must differ from that of every $a+bt+c\psi_w(t)$. The first three coefficients determine $a,b,c$. The remaining $N-2=2m-1$ equations for equality have independent derivatives in coefficient space, since varying $G$ by $(u\cdot x)^j$, $3\le j\le N$, gives exactly $t^j$. The parameter manifold $TS^{m-1}$ has dimension $2m-2$. Therefore the smooth zero set in its product with coefficient space has dimension one less than coefficient space. Its projection has measure zero by Sard's theorem, using a countable atlas. Thus both requirements can be met simultaneously.

If arbitrarily small balls contained $N+1$ coplanar graph points, take a sequence of such configurations shrinking to zero. A plane projects onto a point, a line or a plane. Projection to a point is impossible by injectivity. On a line the vertical direction gives a nontrivial combination of $F,G$ agreeing with an affine function of the line parameter. The coefficient on $G$ must be nonzero since $F$ is strictly quadratic there. Thus $G$ agrees with a quadratic at the nodes. In projection rank two, both outputs agree with affine functions of the projected input, so the nodes lie on a circle and $G$ agrees with an affine function there.

For lines or circles of radii bounded below, pass to a subsequence and parametrize near a node $p$ by $p+\gamma_{u,w}(t)$, with $u$ unit tangent and $w$ pointing to the centre with length $1/(2R)$ for a circle of radius $R$, or zero for a line. The formula follows from $|\gamma_{u,w}(t)|^2=\psi_w(t)$. All nodes are on this local branch for large indices, with distinct parameters tending to zero. The parameters $u,w$ converge along a subsequence and the parametrizations converge in $C^N$ on a common interval. At the nodes $G(p+\gamma_{u,w}(t))=a+bt+c\psi_w(t)$. Normalize the coefficients $(1,-a,-b,-c)$ to unit length and pass to a limit. Repeated Rolle forces all derivatives through order $N$ of the limiting combination to vanish at zero. The coefficient on $G$ cannot vanish since $1,t,\psi_w$ have independent two-jets. This contradicts requirement 2.

For circles with radii $R\to0$, the centres $p$ tend to zero. Use converging orthonormal frames for their planes. On $p+R e(\theta)$ the difference of $G$ and the fitted affine function is a trigonometric polynomial of degree at most $N$. By requirement 1, for some $2\le j\le m$ its $j$-th coefficient has size at least a constant times $R^j$ along the subsequence. Indeed its leading term is $R^j/j!$ times the indicated harmonic at $p$ with remainder $O(R^{j+1})$. All coefficients of orders above $m$ are $O(R^{m+1})$. Divide by the largest coefficient modulus and pass to a convergent subsequence of coefficients. The limit is a nonzero trigonometric polynomial of degree at most $m$. Clustering the $N+1$ zeros on the circle and applying repeated Rolle in local angular charts gives at least $N+1$ zeros with multiplicity in the limit. The maximum is $2m$, as seen by multiplying by $e^{im\theta}$ and using the polynomial root bound. This is the final contradiction.
