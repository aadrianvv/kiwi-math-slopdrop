# A curvature-dependent bound for coplanar points

**Status** ⬜ Proposed proof. This is a direct extension of the star-shaped section argument of [S. Sarkar, arXiv:2610.14032](https://arxiv.org/abs/2610.14032), Sections 2 and 3. His Proposition 3.3 gives the case $k=3$ below. We use his Lemma 2.1 to eliminate several continuous Fourier coefficients simultaneously.

**Claim.** Let $U\subset\mathbb R^m$ be nonempty and open, $F:U\to\mathbb R$ of class $C^2$, and $G:U\to\mathbb R$ continuous. If at some point $D^2F$ has $k\ge 3$ eigenvalues of the same strict sign, the graph of $(F,G)$ contains $2k$ distinct coplanar points.

In particular, for Green's local problem with a $C^2$ codimension-two submanifold in $\mathbb R^n$, $n\ge7$, every nonempty open patch contains at least

$$
2\left\lceil\frac{n-2}{2}\right\rceil
$$

points of one affine two-plane. Indeed, put $m=n-2$ in a graph chart. If some Hessian of $F$ is nonsingular, the claim applies by counting signs. Otherwise the constant-rank argument in [Section 2](PROOF.md#2-two-elementary-reductions) gives a line segment where $F$ is affine, which yields infinitely many coplanar graph points. The constant-rank argument needs only $C^2$ regularity. When the patch admits a definite normal Hessian, the claim gives $2n-4$ points.

## Proof

Restrict to a $k$-dimensional slice, change the sign of $F$ if needed, translate the point to zero and subtract the affine tangent function. Then $F(0)=0$, $dF(0)=0$ and $D^2F$ is uniformly positive definite on a small ball. For small fixed $c>0$, $F=c$ has a continuous positive radial parametrization $u\mapsto\rho(u)u$ on $S^{k-1}$. Indeed $F(ru)$ is strictly increasing on every ray in the ball, with a uniform positive lower bound at its boundary.

For an orthonormal two-frame $V$ put $u(\theta)=V(\cos\theta,\sin\theta)$, $x(\theta)=\rho(u(\theta))u(\theta)$ and $E=\operatorname{im}V$. Write $\langle\cdot\rangle$ for the angular mean. Following Sarkar, define on $E$

$$
M_E=\langle \rho(u)u\otimes u\rangle,\qquad
b_E=M_E^{-1}\langle G(x)u\rangle,\qquad
a_E=\langle G(x)-b_E\cdot x\rangle.
$$

These choices are independent of the frame on $E$, and $M_E$ is positive definite since $\rho>0$. The residual $h_V(\theta)=G(x(\theta))-a_E-b_E\cdot x(\theta)$ has zero mean and first Fourier coefficient by construction.

For each $2\le j\le k-1$ let $\phi_j(V)=\langle h_V(\theta)e^{-ij\theta}\rangle$. These complex functions are continuous, as is seen by computing each integral and matrix inverse in the frame coordinates. Choose any odd prime $p>k$. Under precomposition of $V$ with a rotation through $2\pi/p$, each $\phi_j$ is multiplied by $e^{2\pi i j/p}$ by change of variable. Sarkar's Lemma 2.1 on the Stiefel manifold of two-frames in $\mathbb R^k$ applies to these $k-2$ functions, since their weights are all nonzero modulo $p$. Hence some frame makes all of them vanish.

The real function $h_V$ is now orthogonal to every trigonometric polynomial of degree at most $k-1$. If it had fewer than $2k$ zeros, its sign changes on the circle would occur at $2s\le 2k-2$ points $\theta_i$. The product $\prod_i\sin((\theta-\theta_i)/2)$, equal to one for the empty product, is a trigonometric polynomial of degree at most $s$. Its product with $h_V$ has a constant weak sign and is nonzero somewhere, contradicting orthogonality. Thus there are at least $2k$ distinct zeros. They yield distinct points of the graph in the plane

$$
\{(x,c,a_E+b_E\cdot x)\mid x\in E\},
$$

proving the claim.

## Comparison

Sarkar's Corollary 1.4 also gives $p$ points for each prime $5\le p\le n-1$ and six points for $n\ge7$. The unconditional count above adds information when $n-1$ is composite and the prime bound falls short, for example eight points at $n=10$ and ten at $n=11$. This proof does not prescribe a regular polygon.
