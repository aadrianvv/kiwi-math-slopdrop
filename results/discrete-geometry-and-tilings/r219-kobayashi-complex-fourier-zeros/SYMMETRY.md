# Central symmetry and Kobayashi's complex zero-set problem

[R219: statements, scope and planar proof](PROOF.md) · [Polytopal case](POLYTOPES.md)

For a convex body $`K\subset\mathbb R^d`$ (compact, convex, nonempty interior) write

```math
F_K(z)=\int_K e^{-2\pi\mathrm i z\cdot x}\,dx,\qquad
Z(K)=\{z\in\mathbb C^d:F_K(z)=0\}.
```

We use a bilinear dot product and Fourier, not Laplace, coordinates. The change from the [main proof](PROOF.md) is to substitute $`-2\pi\mathrm i z`$ and multiply by the volume; conjugation below always refers to these Fourier coordinates. No zero multiplicities are supplied in the data.

**Theorem.** In every dimension, if $`K`$ is centrally symmetric and $`Z(L)=Z(K)`$ for any convex body $`L`$, then $`L`$ is a translate of $`K`$. Moreover $`Z(K)=-Z(K)`$ if and only if $`K`$ is centrally symmetric up to translation.

This is a case of Kobayashi's 1986 problem [1, 2]. [Kobayashi, Remark 2.3.25](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/tk8-nullvar-1989.pdf#page=32) treats injectivity within a strictly convex, centrally symmetric class. See also [Corollary 3.2 in his 1994 exposition](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/tk25-radon75.pdf#page=8) for real zeros in that setting. Here we require the complex zero set but allow nonsmooth bodies and an unrestricted competitor. Unlike the positive-density hypothesis in [3, Theorem 1.3], the hypothesis here is symmetry of just one body. The argument does not address all pairs of nonsymmetric bodies.

For a complex analytic hypersurface $`D`$, put $`D^*=\{\bar z:z\in D\}`$, and for a meromorphic function $`r`$ put $`r^*(z)=\overline{r(\bar z)}`$. Write $`\operatorname{div}F`$ for the zero hypersurfaces of $`F`$ counted with vanishing orders on their smooth generic parts. A reduced irreducible hypersurface is counted once. The following is the main assertion. It applies also to noncentrally symmetric $`K`$.

**Divisor obstruction.** For $`F=F_K`$ there is no nonempty reduced irreducible hypersurface $`D`$ such that

```math
D+D^*\le \operatorname{div}F. \tag{1}
```

In other words, distinct conjugate components cannot both occur, and a self-conjugate component cannot be repeated.

To see why the theorem follows, note $`F_K^*(z)=F_K(-z)`$. A body symmetric about zero has $`F_K(-z)=F_K(z)`$, and translation does not affect the zeros. Conversely, if $`Z(K)=-Z(K)`$, then $`Z(K)`$ is conjugation invariant. By the obstruction all irreducible components are self-conjugate and simple. Thus any other body with the same zero set also has precisely this divisor, including multiplicities. Center the two bodies at their centroids and divide their transforms by the respective volumes. The quotient is everywhere holomorphic and nonvanishing by local factorization. On each complexified real line through the origin, the two entire functions of exponential type have the same zeros with multiplicities. Hadamard factorization gives an exponential of an affine function as their quotient, and their common value one and zero first derivatives at the origin make this quotient one. Fourier uniqueness now identifies the two centered bodies. Applying this comparison also to $`K`$ and $`-K`$ proves the converse symmetry assertion.

In dimension one the obstruction follows from the simple real zeros for an interval. Assume $`d\ge2`$ and suppose (1).

## 1. The reproducing identity

If an entire function $`G`$ is in $`L^2(\mathbb R^d)`$ on the real axis and obeys

```math
|G(z)|\le C(2+|z|)^N\exp(2\pi h_K(\operatorname{Im}z)),\qquad
h_K(y)=\max_{x\in K}x\cdot y, \tag{2}
```

then

```math
\int_{\mathbb R^d}G(\xi)\overline{F(\xi)}\,d\xi=G(0). \tag{3}
```

Indeed, the Paley–Wiener–Schwartz theorem with the indicated compact convex support gives a distribution supported in $`K`$ whose transform is $`G`$. By Plancherel it is an $`L^2`$ function $`g`$, and compact support makes it integrable as well. The left side of (3) is $`\int_Kg=\int g`$.

We will construct a meromorphic $`r`$ with a pole on $`D`$, holomorphic off $`D`$ and vanishing at zero, for which $`G=Frr^*`$ is entire and satisfies both conditions above. Then (3) gives

```math
0=\int_{\mathbb R^d}|F(\xi)|^2|r(\xi)|^2\,d\xi .
```

Here the equality of the integrands in (3) and this formula holds off the real zeros of $`F`$, a null set. Even on a small real ball about zero, this forces $`r`$ to vanish identically, contradicting its pole and completing the proof.

## 2. A logarithmic derivative with controlled growth

We give details to control clusters of zeros without any separation assumption. We use only local holomorphic equations of $`D`$. By standard local factorization of holomorphic functions, near each point take a reduced defining function $`a`$ for $`D`$, using $`1`$ off $`D`$. Different local choices differ by holomorphic units, so the distributions

```math
T_{j\bar k}=\partial_{z_j}\partial_{\bar z_k}\log|a|,\qquad
\lambda=\Delta\log|a|=4\sum_j T_{j\bar j}
```

are globally defined. Here $`\Delta`$ is the real Laplacian in $`m=2d`$ coordinates. Plurisubharmonicity gives a positive Hermitian matrix of measures $`T`$; in particular each entry has variation bounded by a constant times $`\lambda`$. Since $`a`$ divides $`F`$ locally, $`0\le\lambda\le\Delta\log|F|`$. The reflected measure $`\lambda^*`$ defined by conjugation enjoys the same bound since $`D^*`$ also occurs. These facts require no global holomorphic factor of prescribed growth.

Write

```math
H(z)=2\pi h_K(\operatorname{Im}z),\qquad
M(z)=\sup_{|\zeta-z|\le2}|F(\zeta)|,\qquad
A(z)=H(z)+C_0-\log M(z)\ge0
```

with $`C_0`$ sufficiently large. Here $`M(z)>0`$, $`\log|F|\le H+\log|K|`$, and $`H`$ is Lipschitz. For $`R\ge1`$,

```math
\lambda(B_R(z))+\lambda^*(B_R(z))
\le C R^{m-2}(R+A(z)). \tag{4}
```

Indeed, center at a point $`z'`$ attaining $`M(z)`$, so $`B_R(z)\subset B_{3R}(z')`$. The subharmonic Jensen formula for $`\log|F|`$ centered at $`z'`$ bounds the mass of its Laplacian on $`B_{3R}(z')`$ by $`C R^{m-2}`$ times the difference between the supremum on $`B_{6R}(z')`$ and $`\log|F(z')|`$: integrate the increasing ball masses against $`r^{1-m}dr`$ from $`3R`$ to $`6R`$. This gives (4). In particular $`\lambda(B_R(0))=O(R^{m-1})`$. Also $`\lambda`$ vanishes near zero because $`F(0)>0`$.

Let $`\Phi(w)=c_m|w|^{2-m}`$ be the real fundamental solution with $`\Delta\Phi=\delta_0`$. Form the real potential

```math
p(z)=\int\big(\Phi(z-w)-\Phi(-w)-\nabla\Phi(-w)\cdot z\big)\,d\lambda(w), \tag{5}
```

with the last dot product in real coordinates. This is locally integrable, $`\Delta p=\lambda`$, and

```math
\int_{B_R(0)}|p|\le C R^{m+1}\log(2+R)\quad (R\ge2). \tag{6}
```

In fact, for $`|w|>2R`$ the subtracted integrand is $`O(R^2|w|^{-m})`$ on $`B_R(0)`$; summing dyadic shells by (4) gives $`O(R)`$ pointwise for that tail. For $`|w|\le2R`$, the integral of $`|\Phi(z-w)|`$ over $`|z|\le R`$ is $`O(R^2)`$, whereas the integrals of $`|\Phi(-w)|`$ and $`|\nabla\Phi(-w)|`$ against $`\lambda`$ up to $`2R`$ are respectively $`O(R)`$ and $`O(\log(2+R))`$, again by dyadic summation. These give (6), and testing (5) with compactly supported smooth functions gives the Laplacian assertion.

We claim

```math
\partial_{z_j}\partial_{\bar z_k}p=T_{j\bar k}. \tag{7}
```

The difference is a harmonic distribution, since locally $`\Delta(p-\log|a|)=0`$. Thus it is smooth by Weyl's lemma. Average it at a fixed point with a smooth radial probability bump of radius $`R`$ obtained by dilation. This average equals the value at the point. In the $`p`$ term move both derivatives onto the bump: (6) bounds it by $`O(R^{-1}\log(2+R))`$. The $`T`$ term is $`O(R^{-1})`$ by (4) at zero. Letting $`R\to\infty`$ proves (7).

It follows that $`p-\log|a|`$ is locally pluriharmonic. Thus each $`2\partial_{z_j}p`$ off $`D`$ extends meromorphically as

```math
\frac{\partial_{z_j}a}{a}+\text{a holomorphic function}.
```

Choose $`j`$ for which this has a pole at some smooth point of $`D`$, and subtract the value at zero to obtain $`r`$. By (1), $`G=Frr^*`$ is entire: at all points the product of the local defining equations for $`D,D^*`$ divides $`F`$, including when they coincide or intersect.

## 3. Bounds for the entire product

The first estimate is in real dimension $`m=2d`$, on balls in complex space:

```math
\int_{B_1(z)}\big(|r(\zeta)|+|r^*(\zeta)|\big)\,d\zeta
\le C\big(1+\log(2+|z|)+A(z)\big). \tag{8}
```

For $`r`$ use the gradient of (5), which is the integral of
$`\nabla\Phi(\zeta-w)-\nabla\Phi(-w)`$. This differentiation holds in local $`L^1`$ by local integrability of the gradient kernel and the subtracted tail estimate below. Put $`R=2+|z|`$.

* On $`|w|>4R`$ the difference is $`O(R|w|^{-m})`$ throughout $`B_1(z)`$, giving $`O(1)`$ after integration by the growth bound at zero.
* On $`|w|\le4R`$ the subtracted gradient contributes $`O(\log R)`$ by the estimate used in (6).
* In the remaining first term, $`|w-z|<2`$ costs $`O(1+A(z))`$, by (4) and the uniform bound on the integral of $`|\zeta-w|^{1-m}`$ over the unit ball.
* For $`2\le |w-z|\le 5R`$, a shell with $`s\le |w-z|<2s`$ costs at most $`Cs^{1-m}\lambda(B_{2s}(z))\le C(1+A(z)/s)`$. Sum over dyadic $`s`$.

For $`r^*`$ the reflected potential uses $`\lambda^*`$, which satisfies (4) with **the same** $`A(z)`$ since $`D^*`$ divides $`F`$. This proves (8).

Apply the submean inequality to $`|G|^{1/2}`$ and then Cauchy–Schwarz to $`|r|^{1/2}|r^*|^{1/2}`$ on the unit ball. As $`G`$ is entire, (8) gives the pointwise bound even at zeros:

```math
|G(z)|\le C M(z)\big(1+\log(2+|z|)+A(z)\big)^2 . \tag{9}
```

Inserting $`M(z)=\exp(H(z)+C_0-A(z))`$ and using $`A(z)\ge0`$ proves (2) with the exact support function of $`K`$.

It remains to show square integrability on the real axis. For $`0<\delta<1`$,

```math
\int_{\mathbb R^d}(1+|\xi|)^\delta |F(\xi)|^2\,d\xi<\infty. \tag{10}
```

Indeed $`|K\triangle(K+h)|=O(|h|)`$ as $`h\to0`$, by slicing into intervals along $`h`$ and bounding the volume of the perpendicular projection. Integrate the squared $`L^2`$ translation difference of $`1_K`$ against $`|h|^{-d-\delta}\,dh`$, using boundedness for $`|h|\ge1`$. By Plancherel and Tonelli this yields (10), since the integral of $`|e^{2\pi\mathrm i h\cdot\xi}-1|^2|h|^{-d-\delta}`$ is a finite positive constant times $`|\xi|^\delta`$ by rotation and scaling.

The same estimate holds for $`M(\xi)`$, $`\xi\in\mathbb R^d`$. Take a smooth compactly supported cutoff $`\chi`$ equal to one on $`K`$. For complex $`w`$ with $`|w|\le2`$, $`F(\xi+w)`$ is the convolution of $`F`$ with the transform of $`\chi(x)e^{-2\pi\mathrm i w\cdot x}`$, a uniformly Schwartz family. Hence

```math
M(\xi)\le C_N\int_{\mathbb R^d}|F(\eta)|(1+|\xi-\eta|)^{-N}\,d\eta,
```

and weighted Young's inequality gives the assertion for sufficiently large $`N`$.

Finally set $`R=2+|\xi|`$. On $`M(\xi)\ge R^{-d-1}`$ we have $`A(\xi)=O(1+\log R)`$, so (9) is square integrable there by the weighted estimate for $`M`$. On $`M(\xi)<R^{-d-1}`$, the bound in (9) is $`O(R^{-d-1}(1+\log R)^2)`$, as follows by writing $`M=R^{-d-1}e^{-s}`$ with $`s>0`$ and absorbing $`s^2`$ by $`e^{-s}`$. This too is square integrable. The conditions of (3) have now been verified, completing the contradiction. $`\square`$

## Sources

1. G. Bianchi, [The covariogram and Fourier–Laplace transform in $`\mathbb C^n`$](https://arxiv.org/pdf/1312.7816v2#page=2), Problem 2, attributing the question to T. Kobayashi (1986).
2. G. Bianchi, [The covariogram problem](https://people.dimai.unifi.it/bianchi/lavori/covariogram_survey14.pdf#page=22), Problem 3.24.
3. S. Chen, [Solutions to Bianchi's covariogram problem and Kobayashi's Fourier zero-set problem for $`C^2_+`$ convex bodies](https://hexagonmath.org/pdf/2611.00679v2#page=3), Theorem 1.3, preprint (2026).
