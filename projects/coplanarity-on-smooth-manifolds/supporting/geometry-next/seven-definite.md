# Seven coplanar points under a definite curvature hypothesis

**Research draft.** In [Green's Problem 73](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=35), write $f(5,2)$ for the guaranteed number of distinct coplanar points in a smooth three-dimensional submanifold of $\mathbb R^5$. We propose the exact value seven for the subclass admitting a definite scalar second fundamental form at some point. The [companion construction](seven-upper.md) also gives the unconditional upper bound $f(5,2)\le7$. The lower bound proved here requires definiteness.

**Theorem.** Suppose $F$ is real and $C^2$ near zero in $\mathbb R^3$, with definite Hessian there, and $G$ is real and continuous. The graph of $(F,G)$ contains seven distinct coplanar points arbitrarily near the graph point over zero.

After subtracting an affine function, changing input coordinates and the sign of $F$, and rescaling a small neighbourhood, we may suppose $F(0)=0$, $dF(0)=0$ and $F$ is arbitrarily close to $|x|^2$ in $C^2$ on the closed ball of radius three. Indeed use $r^{-2}F(rx)$ after normalizing the Hessian to $2I$. These changes preserve coplanarity.

## A four-parameter family

Use the closed unit disk bundle of the tangent bundle of $S^2$,

$$
M=\{(u,w): |u|=1,\ u\cdot w=0,\ |w|\le1\}.
$$

Put $s=|w|$ and, for $s>0$, $v=w/s$. In the plane $x=tu+zv$ take seven distinct cyclically ordered points on

$$
s F(tu+zv)=(1-s)z+s^2. \tag{1}
$$

At $s=0$ we want fixed points $t_j u$, and at $s=1$ the seven directions from zero must form a regular heptagon. Here are details giving continuous choices.

* For $0\le s\le1/2$ use $t_j=j/16$, $j=-3,-2,\ldots,3$. Take the solution $-1\le z_j\le1/4$. For the model $F=|x|^2$, the left side minus the right side is strictly positive at $-1$, strictly negative at $1/4$, and its $z$ derivative is at most $-1/4$ on this interval. These strict endpoint signs and strict monotonicity persist uniformly under the small perturbation. As $s\to0$, $z_j\to0$ uniformly, giving the required continuous extension independently of $v$.
* For $1/2\le s\le1$, equation (1) cuts out the boundary of a strictly convex body containing zero in the plane. Indeed the left minus right is strictly convex, negative at zero and positive on the radius-three circle. Each direction has one boundary point depending continuously on the parameters. Label directions by $u\sin\theta-v\cos\theta$. At $s=1/2$ the previous seven points give angles $\theta_j$ in $(-\pi/2,\pi/2)$ increasing in $j$, since for the model $z_j=1/2-\sqrt{3/4-t_j^2}$ and the strict inequalities persist. Interpolate the angles linearly from these values to $2\pi j/7$ as $s$ goes to one. The order and distinctness persist. Take the radial boundary points in these directions.

Write $x_j$ for these points, and now let $t_j,z_j$ denote their actual coordinates throughout. For every $s>0$ the sampled points are in strict convex position in cyclic order. For $s\le 1/2$ this follows also from strict convexity of the lower graph in $t$, by implicit differentiation of (1). At $s=0$ the points $(t_j,F(t_j u))$ instead are in strict convex position in cyclic order.

## Four residual coefficients

Write $k_j=(1-s)F(x_j)+s z_j$, extended at $s=0$ by $F(t_j u)$. When $s>0$, (1) shows $k_j$ is affine in $z_j$ with strictly positive slope. The three vectors $1,t,k$ of sampled values thus span precisely the restrictions of affine functions of the projected coordinates for $s>0$. At zero they span the affine functions of $(t_j,F(t_j u))$.

There is a unique linear combination of $1,t,k$ whose discrete Fourier coefficients at $0,1,-1$ match those of $(G(x_j))_j$. Indeed any nonzero affine function on seven points in strictly convex cyclic order is nonzero somewhere and has at most two cyclic sign changes after zeros are omitted. If it has both signs, a chord of the regular heptagon's circumcircle with endpoints in the two gaps between sign blocks gives an affine function on the regular heptagon with those same signs wherever prescribed. For one sign use a constant. The dot product is strictly positive, contradicting orthogonality to the constant, sine and cosine of the first frequency. This proves injectivity between three-dimensional spaces, hence invertibility.

Subtract that linear combination and denote the residual by $h_j$. The continuous map

$$
\Phi:M\longrightarrow\mathbb C^2,\qquad
\Phi_k=\sum_{j=-3}^3 h_j e^{-2\pi i kj/7},\quad k=2,3,
$$

has the desired property at any zero. In fact all discrete modes vanish there since the data are real, so $G$ agrees with the fitted function on all seven points. For $s>0$ both $F$ and $G$ are affine in the projected plane on the samples, by (1). At $s=0$ the input lies on a line and $G$ agrees with an affine function of $t$ and $F$, which also puts the lifts in an affine two-plane.

## The boundary degree

The boundary of $M$ is the oriented frame space $SO(3)$ via columns $(u,v,u\times v)$. Rotating the first two columns through angle $2\pi/7$ shifts the boundary samples by one place. Since the affine fit is unique and the space of first modes is cyclically invariant, the residuals shift in exactly the same way. Thus for $\zeta=e^{2\pi i/7}$, the two components of $\Phi$ acquire factors $\zeta^2,\zeta^3$.

Suppose $\Phi$ has no zero. Its normalization gives a map $M\to S^3$. Its boundary restriction has degree zero, since the oriented boundary fundamental class dies in $H_3(M)$, or simply because $M$ retracts onto $S^2$. Compose this restriction with the unit-quaternion cover $S^3\to SO(3)$ and call the resulting degree-zero map $g$.

Identify the unit quaternions with $(z_1,z_2)\in S^3\subset\mathbb C^2$ via $z_1+jz_2$, with $i$ the third coordinate axis of the frame. Right multiplication by $\exp(2\pi i/7)$ acts by common scalar multiplication by $\zeta$ and descends to rotating the first two columns through $4\pi/7$ under quaternion conjugation. Hence

$$
g(\zeta z_1,\zeta z_2)=(\zeta^4 g_1(z),\zeta^6 g_2(z)).
$$

The normalized map $(z_1^4,z_2^6)/\|(z_1^4,z_2^6)\|$ has the identical equivariance and has degree $24$. In polar coordinates the two angles multiply by four and six and the first output modulus increases strictly from zero to one with the first input modulus.

Two maps with this equivariance have degrees congruent modulo seven. To see it, lift a triangulation of the quotient of the domain by the free scalar action, giving free orbits of cells upstairs. Homotope the maps equivariantly to agree on the two-skeleton: on one cell per orbit at each stage the needed extension exists since $S^3$ is path connected and $\pi_1(S^3)=\pi_2(S^3)=0$. Extend the homotopy across the three-cells by homotopy extension, again one per orbit. The degree difference is the sum of the degrees obtained by gluing the two maps on each oriented three-cell along its common boundary with opposite orientations. This follows by cancellation on the fundamental chain. Both group actions preserve orientation, so the seven summands per orbit are equal. Thus $\deg g\equiv24\not\equiv0\pmod7$, a contradiction.

This proves the theorem.

## Relation to previous bounds

[Sarkar, arXiv:2610.14032](https://arxiv.org/abs/2610.14032), Section 3, uses a star-shaped section to obtain six points under this curvature hypothesis. The preceding family varies the section all the way to a collinear input configuration. Its boundary is a cyclic Fourier problem of the kind used in Section 2 of that paper. The extension to the disk bundle is what supplies the degree obstruction here.
