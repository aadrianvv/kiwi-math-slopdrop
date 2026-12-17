# A smooth annulus without straight arcs admitting an exponential Riesz basis

**Example.** There exists a bounded connected open subset of $\mathbb R^2$ with one hole, $C^\infty$ boundary and no straight boundary arc, whose $L^2$ has a Riesz basis of real exponentials. In particular the topological obstruction in [the normal-pairing theorem](riesz-gauss-euler.md) is sharp for the number of holes of a connected smooth planar domain. Real analyticity there cannot simply be weakened to $C^\infty$.

## 1. Matching the jets

For $0\le t\le1$ put
\[
 b(t)=\begin{cases}\exp(-1/(t(1-t)))&0<t<1,\\0&t=0,1,\end{cases}
 \qquad
 \theta(t)=\frac\pi2\,\frac{\int_0^t b(s)\,ds}{\int_0^1 b(s)\,ds}.
\]
Thus $\theta$ increases strictly from $0$ to $\pi/2$, with all positive-order derivatives zero at the endpoints, and $\theta(1-t)=\pi/2-\theta(t)$. Let $c$ be the reciprocal of $\int_0^1\cos\theta(s)\,ds$, which equals the reciprocal of $\int_0^1\sin\theta(s)\,ds$. The arc
\[
                       A(t)=(0,-1)+c\int_0^t
                                   (\cos\theta(s),\sin\theta(s))\,ds
\]
runs from $(0,-1)$ to $(1,0)$ in the lower right quarter square. It turns from horizontal rightwards to vertical upwards. Its speed is $c$, all derivatives of order at least two vanish at either endpoint, and its curvature is strictly positive in the interior.

For each $a\in\{1,3\}$ take this corner translated by $(a,-a)$ and its rotations about the origin by multiples of $\pi/2$. Connect their endpoints by the four waves
\[
\begin{array}{ll}
 (s,\ \pm(a+1)+w_a(s)),& -a\le s\le a,\\
 (\pm(a+1)+w_a(s),\ s),& -a\le s\le a,
\end{array}
\qquad
 w_a(s)=\tfrac14 b\big((s+a)/(2a)\big).
\]
The same sign of the wave perturbation is used on two opposite sides. Each has the full jet of its straight side at both ends. In coordinates along the tangent the corner also has the full jet of the straight side (invert its nonzero tangent coordinate derivative). Consequently the joined curve is $C^\infty$ everywhere. No open arc is straight, since the corner curvature is positive in the interior and $w_a$ is analytic and nonaffine on $(-a,a)$.

The curve is simple: each corner interior has both absolute coordinates strictly larger than $a$ in its prescribed quadrant; each wave interior has its parameter coordinate strictly between $-a$ and $a$ and its other coordinate of absolute value greater than $a$. Let $D_a$ be its bounded interior. It contains the square $[-a,a]^2$ (deform the waves to the original straight sides without meeting that square, or count intersections of the positive horizontal ray). Its closure is contained in $[-a-5/4,a+5/4]^2$. Thus $\overline D_1\subset D_3$, and
\[
                               \Omega=D_3\setminus\overline D_1
\]
is a smooth topological annulus.

## 2. Periodized boundary cancellation

The locally finite periodization $f(x)=\sum_{m\in\mathbb Z^2}\mathbf1_\Omega(x+m)$ has zero distributional gradient. Indeed the derivative of the indicator of a smooth bounded region is its negative outward-normal surface measure. On each curve opposite waves are integer translates, with opposite outward normals at corresponding points, so their periodized contributions cancel. Each outer corner and the corresponding inner corner are also integer translates since their centers differ by a rotation of $(2,-2)$. Their normals as boundary components of $\Omega$ are opposite, so the contributions cancel. Endpoints have arclength zero.

Therefore $f$ is constant almost everywhere. The constant is a positive integer, since $f$ counts a finite number of representatives and $\Omega$ has positive area. In fact it is $48$: the waves on opposite sides give equal and opposite area changes; for straight sides the region is the central square of area $4a^2$, four strips of total area $8a$, and four corners of area independent of $a$. Thus $\Omega$ lattice multitiles at this level. [Kolountzakis, *Multiple lattice tiles and Riesz bases of exponentials*, Theorem 1](https://arxiv.org/pdf/1305.2632#page=3) applies to bounded measurable lattice multitiles and gives the asserted Riesz basis. For this Jordan measurable example the earlier Grepstad–Lev version suffices as well.

Explicitly take $\bigcup_{j=0}^{47}(\mathbb Z^2+jv)$ with $v=(\sqrt2,\sqrt3)$. Over almost every point of the unit cell the 48 occupied integer translates are distinct and range among only finitely many configurations. The corresponding $48$ complex numbers $\exp(2\pi i v\cdot m)$ are distinct by rational independence of $1,\sqrt2,\sqrt3$. After folding, synthesis is ordinary Fourier synthesis on 48 copies of the unit cell, followed by column phases and a Vandermonde matrix on these numbers. Its inverse is uniformly bounded by finiteness of configurations.
