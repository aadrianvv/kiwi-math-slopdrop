# Sharp flat trace criteria for higher-order elliptic systems

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r227.md)

## 1. Hyperplanes

Let $A(D):V\to W$ be a homogeneous constant-coefficient differential operator of order $k\ge1$ on $\mathbb R^n$, $n\ge2$, acting between finite-dimensional real inner product spaces. Write $A(\xi)$ for its polynomial symbol with the factors of $\mathrm i$ suppressed. Ellipticity means injectivity at every nonzero real $\xi$.

**Theorem 1.** The estimates

$$
 \int_\Sigma |D^{k-1}u|\,d\mathcal H^{n-1}
 \le C\int_{\mathbb R^n}|A(D)u|\,dx
 \qquad(u\in C_c^\infty(\mathbb R^n;V))
\tag{1}
$$

hold on every affine hyperplane $\Sigma$ if and only if $A$ is elliptic and strongly canceling, i.e.

$$
 \bigcap_{\xi\in H\setminus\{0\}}\operatorname{im}A(\xi)=\{0\}
 \quad\text{for every two-dimensional linear subspace }H.
$$

One can take the same constant on all hyperplanes.

Necessity is [Gmeineder, Raiţă and Van Schaftingen, Proposition 1.3](https://arxiv.org/pdf/1903.08633#page=4). Sufficiency answers their [Open Problem 5.3, p. 20](https://arxiv.org/pdf/1903.08633#page=20). They already give the equivalence in the first-order case and sufficiency of complex ellipticity for general order. The right side in (1) is over the **whole space**, not just one halfspace as in [the boundary-ellipticity problem](https://arxiv.org/pdf/2211.08167#page=1). Nor is this a statement for arbitrary Frostman measures.

The construction below chooses a left inverse depending on the plane. It integrates to zero along frequency fibers transverse to that plane, in a principal-value sense. Its physical kernel then vanishes along the plane off zero. We give the proof for all codimensions, since this separates two kinds of cancellation.

## 2. Arbitrary codimension

Assume ellipticity. Fix $1\le q\le k$ with $q<n$, put $j=k-q$, and write

$$
 C(H)=\bigcap_{\xi\in H\setminus\{0\}}\operatorname{im}A(\xi),
 \qquad
 B(\xi)v=\xi^{\otimes j}\otimes A(\xi)^\dagger v\quad(\xi\ne0)
$$

for any linear subspace $H$ and for the order $-q$ symbol $B$. Here $A^\dagger=(A^*A)^{-1}A^*$.

**Theorem 2.** On every affine $(n-q)$-plane $\Sigma$ one has

$$
 \int_\Sigma |D^j u|\,d\mathcal H^{n-q}
 \le C_\Sigma\|A(D)u\|_1 \qquad (u\in C_c^\infty)
\tag{2}
$$

if and only if both conditions below hold:

* For each $q$-dimensional subspace $N$,

$$
 \left(\int_{S^{n-1}\cap N} B(\omega)\,d\sigma_N(\omega)\right)v=0
 \qquad(v\in C(N)).
\tag{3}
$$

* $C(H)=\{0\}$ for every $(q+1)$-dimensional subspace $H$.

The sphere carries its ordinary surface measure. Condition (3) is the weak cancellation condition on normal sections, familiar from the pointwise endpoint of [Raiţă, Theorem 1.3](https://arxiv.org/pdf/1712.01251#page=4) and [Stolyarov, Theorem 1.2 and Section 4](https://arxiv.org/pdf/2006.11617#page=3). The first adjustment below is the spherical extension device of [Stolyarov, Lemma 2.4](https://arxiv.org/pdf/2006.11617#page=6), here in explicit matrix form. The second adjustment is along affine frequency fibers.

For $q=1$, (3) is automatic by oddness of $B$ and the second condition is precisely strong cancellation. For general $q$ the statement allows a different constant for different orientations. For example, when $n=3$, $k=q=2$, the scalar-input operator $(\Delta,\partial_3^2)$ is elliptic and canceling on the whole space, but (3) fails on the first coordinate plane. Thus the second condition alone is insufficient in general.

## 3. Sufficiency

Fix an orthogonal decomposition $\mathbb R^n=T\oplus N$, $\dim N=q$, with $T$ parallel to the plane. Put $P(\xi)=I-A(\xi)A(\xi)^\dagger$, the orthogonal projection onto the complement of the symbol image. We will modify $B$ by smooth symbols of the form $L(\xi)P(\xi)$ without changing its action on $\operatorname{im}A(\xi)$.

First form the matrix $S=\int_{S^{n-1}\cap N}P(\omega)\,d\sigma_N(\omega)$ and put $R=\int_{S^{n-1}\cap N}B(\omega)\,d\sigma_N(\omega)$. By positivity $\ker S=C(N)$, so (3) gives $R S^\dagger S=R$, where $S^\dagger$ is inverse on the orthogonal complement of the kernel and zero on the kernel. Thus

$$
 B_1(\xi)=B(\xi)-|\xi|^{-q} R S^\dagger P(\xi)
$$

has zero spherical mean on $N$. For odd $q$ one has $R=0$ by parity, so $B_1=B$.

For $\theta\in T$, $|\theta|=1$, define

$$
 F(\theta)=\lim_{L\to\infty}\int_{\{s\in N:\ |s|<L\}} B_1(\theta+s)\,ds .
$$

Indeed $B_1(\theta+s)-B_1(s)=O(|s|^{-q-1})$ for $|s|\ge2$, and the subtracted term integrates to zero on every such annulus. Derivatives in $\theta$ of positive order have integrable tails as well; hence $F$ is smooth.

Choose a nonnegative smooth radial cutoff $\chi$ on $N$ supported in the unit ball and positive on a neighborhood of zero. The matrix

$$
 S_\theta=\int_N\chi(s)P(\theta+s)\,ds
$$

is positive definite. In fact a kernel vector belongs to $\operatorname{im} A(\theta+s)$ throughout that neighborhood by continuity. The maximal minors of the symbol augmented by that vector, of size $\dim V+1$, are polynomials vanishing on this open set of $s$. They vanish identically, giving inclusion for every $s\in N$ by ellipticity. Homogeneity and continuity then give membership in $C(N+\mathbb R\theta)$, so the vector is zero.

For $v\in T\setminus\{0\}$ and $s\in N$, set $\theta=v/|v|$ and put

$$
 B_2(v+s)=B_1(v+s)-
 |v|^{-q}F(\theta)S_\theta^{-1}\chi(s/|v|)P(v+s).
$$

The correction is supported away from the normal directions on the sphere and extends by zero there. This is a smooth symbol off zero of degree $-q$ agreeing with $B$ on the symbol images. It has parity $(-1)^q$, since $P$ and $\chi$ are even and $F$ inherits the parity of $B_1$. By scaling the fiber integral,

$$
 \lim_{L\to\infty}\int_{|s|<L}B_2(v+s)\,ds=0
 \quad(v\in T\setminus\{0\}).
\tag{4}
$$

### The physical kernel

Use the Fourier convention with derivative symbol $\mathrm i\xi$. Let $K=\mathcal F^{-1}(\mathrm i^{-q} B_2)$. This is a locally integrable homogeneous kernel of degree $q-n$, smooth off zero. To see the regularity directly, use a smooth dyadic partition: frequency annuli of radius $l$ contribute at most $C_M l^{n-q}(1+l|x|)^{-M}$ with an extra $l^j$ for derivatives of order $j$. Their absolute sum is bounded by $C|x|^{q-n}$ at order zero, giving the distributional identity by local integrability and rapid decrease of test functions. Homogeneity follows by dilation.

We claim $K(x)=0$ for $x\in T\setminus\{0\}$. Test against a smooth compactly supported function of the tangential variable supported off zero times a radial smooth compactly supported approximate identity of scale $\tau$ in $N$. On the physical side we obtain the restriction in the limit. On the frequency side the normal integral is, up to constants,

$$
 \int_N B_2(v+s)\widehat\phi(\tau s)\,ds ,
$$

where $\phi$ is radial of integral one. For each nonzero $v$, scale $s$ by $|v|$. In the resulting integral subtract $B_2(s)$ on $|s|\ge2$ in the scaled variable, which does not change it since the multiplier there is radial and $B_2$ has zero mean on the normal sphere. The remainder is uniformly integrable for unit $\theta$, giving a uniform bound independent of $v,\tau$, and limit zero by (4). The tangential test has integrable Fourier transform, so dominated convergence proves the claim.

The vanishing and smoothness on the sphere imply

$$
 |K(x+y)|\le C_N\frac{|y|}{(|x|^2+|y|^2)^{(n-q+1)/2}},
 \qquad x\in T,\quad y\in N,\quad x+y\ne0 .
$$

In particular $\int_T |K(x+y)|\,dx$ is bounded independently of $y$, by dilation when $y\ne0$ and by vanishing otherwise. Since $D^j u=K*A(D)u$ by the symbol identity, Tonelli's theorem proves (2). The equality holds pointwise on smooth compactly supported tests because the convolution is smooth. For $q=1$ all symbol bounds are uniform: the first adjustment is absent, the orthonormal normal and tangential directions range over a compact set, and the smooth positive matrices $S_\theta$ have a uniform positive lower eigenvalue there. This completes Theorem 1.

## 4. Necessity for Theorem 2

If $H$ has dimension $q$ or $q+1$, (2) implies the analogous trace inequality in $H$ for the restricted operator and planes of dimension $\dim H-q$. Indeed write $u(x+y)=v(x)\psi(y/R)$ for $x\in H$, $y\in H^\perp$, with nonzero compactly supported smooth $\psi$. Trace on the chosen plane in $H$ plus $H^\perp$, retain only tangential-to-$H$ derivative components, divide by the volume factor $R^{n-\dim H}\|\psi\|_1$, and send $R\to\infty$. Derivatives falling on the cutoff cost $O(R^{-1})$. When $H$ is the whole space no cutoff is needed. The resulting inequalities extend to Schwartz tests by cutoff approximation.

Take $w\in C(H)$ and a radial $\phi\in C_c^\infty(H)$ equal to one near zero. In frequency variables in $H$, set

$$
 \widehat v_\tau(\xi)=\mathrm i^{-k} A(\xi)^\dagger w
    \big(\phi(\tau\xi)-\phi(\xi)\big),\qquad 0<\tau<1 .
$$

These are Schwartz tests. Real $w$ and real radial cutoffs have the correct Hermitian symmetry. The $L^1$ norm of the restricted $A(D)v_\tau$ is uniformly bounded because its transform is $w(\phi(\tau\xi)-\phi(\xi))$.

When $\dim H=q$, evaluate the $j$th derivative at zero. Its value is a nonzero constant times the left side in (3) times $\log(1/\tau)$, by the radial integral $\int_0^\infty(\phi(\tau r)-\phi(r))\,dr/r=\log(1/\tau)$. Thus (3) is necessary.

When $\dim H=q+1$, if $w\ne0$ then the inverse transform in $H$ of $\mathrm i^{-q} B(\xi)w$ is a nonzero locally integrable kernel $J$ homogeneous of degree $-1$ and smooth off zero, by the same annular argument as before. It is nonzero because $A(\xi)^\dagger w\ne0$. Some unit $e\in H$ has $J(e)\ne0$. Off zero the derivatives $D^j v_\tau$ converge pointwise to $J$ minus the inverse transform of $\mathrm i^{-q}B(\xi)w\phi(\xi)$, the latter bounded by frequency integrability. This follows by approximate-identity convergence of the high cutoff applied to $J$. On the ray $r e$, $0<r<1$, the limit is not integrable because $J(re)=r^{-1}J(e)$. Fatou contradicts the trace bound on that line. Hence $C(H)=\{0\}$, completing the proof.

## Reproducibility

The proof is analytic. It does not use computer calculations or a finite search.
