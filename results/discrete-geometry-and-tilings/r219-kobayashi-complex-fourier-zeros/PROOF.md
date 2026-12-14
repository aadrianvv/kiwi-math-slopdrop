> **ID:** `R219` · **Category:** Partial result on an externally posed problem
> **Field:** Discrete geometry and tilings · **Source Year:** 1986
> **Target / Source:** [Kobayashi, §1](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/toba1986.pdf#page=2) · [Bianchi, Problem 2](https://arxiv.org/pdf/1312.7816v2#page=2)
> **Verification Status:** ⬜ No Lean verification or computational proof
> **Companion Proofs:** [A polytopal body](POLYTOPES.md) · [A centrally symmetric body](SYMMETRY.md)
> **Scope & Prior-Work Credit:** Uniqueness for all planar pairs; in any dimension if at least one body is polytopal or centrally symmetric. Earlier results cover smooth positively curved planar pairs and other restricted classes. **Not the unrestricted all-dimensional conjecture.**
> **Epistemic Status:** Proposed AI-assisted proofs, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED (AI full read) · [report](../../../review/reports/r219.md)

---

# Kobayashi's complex Fourier zeros: all planar pairs and two higher-dimensional cases

## Statements and scope

For a convex body $`A\subset\mathbb R^d`$ (compact, convex, nonempty interior) use the normalized Laplace transform

```math
F_A(z)=\frac{1}{|A|}\int_A e^{z\cdot x}\,dx,\qquad z\in\mathbb C^d,
\qquad Z(A)=\{z:F_A(z)=0\},
```

where the dot product is bilinear. Substituting $`-2\pi\mathrm i z`$ gives the normalized Fourier transform, so equality or inclusion of complex zero sets is unchanged after the same coordinate change for all bodies. Each complex line through zero is also unchanged. No multiplicities are supplied. Translation multiplies $`F_A`$ by a zero-free exponential.

**Results.** If $`Z(A)=Z(B)`$, the bodies are translates in each of the following cases:

1. **All planar pairs.** In dimension two it even suffices that, for every $`v`$ in some uncountable subset of the real unit circle, the entire functions $`s\mapsto F_A(sv)`$ and $`s\mapsto F_B(sv)`$ have the same zeros as sets in $`\mathbb C`$. The proof is below.
2. **One body a polytope, in any dimension.** The [polytopal proof](POLYTOPES.md) also shows that if only $`Z(K)\subseteq Z(P)`$ with $`P`$ a polytope, then $`K`$ is polytopal and $`P=K+S`$ for a polytope $`S`$, possibly lower dimensional.
3. **One body centrally symmetric, in any dimension.** The [divisor proof](SYMMETRY.md) also shows that $`Z(A)=-Z(A)`$ holds exactly for centrally symmetric bodies, allowing any center.

The last two cases impose **no further condition on the other convex body**. The arguments are independent. They do not settle arbitrary pairs in dimension at least three. The data are complex zeros, not just real zeros, the modulus on real frequencies, or the width and antipodal curvature ratio.

**Prior work.** Kobayashi posed the injectivity question in [1986, pp. 1–2](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/toba1986.pdf#page=1); see Bianchi [1, Problem 2; 2, Problem 3.24] for the precise convex-body formulation. Kobayashi [3, Corollary 1.12 and Definition 2.1.5] proves the planar case for smooth positively curved pairs. His [1994 exposition, Corollaries 3.2–3.3](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/tk25-radon75.pdf#page=8) also records uniqueness from real zeros within a restricted centrally symmetric class. Ryadovkin and Filonov [4] studied real Fourier zeros of centrally symmetric planar convex domains.

Chen [5, Theorem 1.3] gives a result in every dimension under a condition on **each** body: the set of directions at which both antipodal surface area densities are positive has positive spherical measure. This includes $`C^2_+`$ pairs but excludes polytopes in dimensions at least two and does not cover arbitrary planar pairs or arbitrary competitors for a symmetric body. None of the three arguments here uses that result.

## Planar proof

## 1. Repeated zeros of a concave density

Let $`p`$ be continuous, concave and nonnegative on $`[0,w]`$, $`w>0`$, and not identically zero. Put

```math
H(s)=\int_0^w e^{st}p(t)\,dt,\qquad a=p(0),\quad b=p(w),\quad
\mu=-p''\ \text{on }(0,w)
```

in the distributional sense, so $`\mu`$ is a positive locally finite measure.

**Lemma.** If $`s`$ is a repeated zero of $`H`$, then $`s=\mathrm i\omega`$ with $`\omega\in\mathbb R\setminus\{0\}`$, $`a=b=0`$, and $`w`$ and all points in $`\operatorname{supp}\mu\cap(0,w)`$ lie in the same lattice $`(2\pi/|\omega|)\mathbb Z`$.

To prove this, use the Dirichlet Green kernel $`G(t,r)=\min(t,r)-tr/w`$:

```math
p(t)=a+(b-a)t/w+\int_{(0,w)}G(t,r)\,d\mu(r). \tag{1}
```

Indeed, on $`[\delta,w-\delta]`$ the corresponding formula with the chord between the new endpoints follows by taking the second distributional derivative and checking the endpoint values. As $`\delta`$ decreases to zero the Green kernels extended by zero increase to $`G`$ (by the explicit interval formula, or by comparison), and the chords converge. This gives (1) by monotone convergence. In particular at $`t=w/2`$ we obtain

```math
\int_{(0,w)}\min(r,w-r)\,d\mu(r)<\infty .
```

No finite endpoint slopes are required.

Integrating (1) against $`s^2 e^{st}`$ gives

```math
\begin{aligned}
s^2 H(s)
&=s(be^{sw}-a)-(b-a)\frac{e^{sw}-1}{w}\\
&\quad+\int_{(0,w)}
\left[1-\frac rw+\frac rw e^{sw}-e^{sr}\right]\,d\mu(r).
\end{aligned}
```

The bracket and its derivative in $`s`$ are $`O(\min(r,w-r))`$ uniformly for $`s`$ in compact sets, by vanishing at both endpoints and bounded $`r`$-derivatives. Thus

```math
e^{-sw}(s^2H(s))'
=a(1-e^{-sw})+wb s+
\int_{(0,w)} r\big(1-e^{-s(w-r)}\big)\,d\mu(r). \tag{2}
```

For $`\operatorname{Re}s>0`$ the right-hand side has strictly positive real part, since at least one of $`a,b,\mu`$ is nonzero. A repeated zero is therefore impossible there. Reflection $`p(t)\mapsto p(w-t)`$ replaces $`H(s)`$ by $`e^{sw}H(-s)`$ and rules out the other open half-plane as well. Since $`H(0)>0`$, write a putative repeated zero as $`s=\mathrm i\omega\ne0`$.

At this zero the real part of (2) is zero, a sum of nonnegative terms. Consequently $`a(1-e^{-\mathrm i\omega w})=0`$ and $`e^{-\mathrm i\omega(w-r)}=1`$ throughout the support of $`\mu`$ in $`(0,w)`$. The whole right-hand side reduces to $`wb\mathrm i\omega`$, so $`b=0`$. Reflection gives $`a=0`$ and $`e^{-\mathrm i\omega r}=1`$ throughout the same support. This support is nonempty by (1). Both $`w-r`$ and $`r`$ are lattice points there, proving the lemma.

## 2. Simplicity in all but countably many directions

Fix a real unit vector $`v`$. Shift the origin of the projection coordinate $`t`$ so that the projection of $`A`$ is $`[0,w]`$. In orthogonal coordinates its sections are intervals $`[l(t),u(t)]`$, with $`l`$ convex and $`u`$ concave. Both functions are continuous also at the endpoints: compactness gives upper semicontinuity of $`u`$ and lower semicontinuity of $`l`$, and the opposite one-sided bounds follow by comparison with their chords. Thus $`p(t)=u(t)-l(t)`$ satisfies the lemma, and the zeros of $`F_A(sv)`$ with their multiplicities are exactly those of $`H(s)`$, since the shift and normalization contribute only a nonvanishing factor.

If a repeated zero occurs then $`p`$ is affine between successive points of the finite lattice grid in $`[0,w]`$ from the lemma. On each such interval both $`u`$ and $`-l`$ lie above their chords. The two nonnegative deviations sum to zero because $`p`$ is affine, so both graphs are affine on that same interval. The body is a polygon, and all its vertex projections are on the grid, up to the coordinate shift.

For a fixed polygon take any three noncollinear vertices $`x_0,x_1,x_2`$. Apart from the two directions with $`v\cdot(x_2-x_0)=0`$, the grid condition forces

```math
\frac{v\cdot(x_1-x_0)}{v\cdot(x_2-x_0)}\in\mathbb Q.
```

Each rational value allows only two unit directions by noncollinearity. Thus for any body at most countably many directions admit a repeated zero; for a nonpolygon none do.

## 3. Removing the exponential ambiguity

Translate each body to put its centroid at zero. This preserves all zero sets and gives $`F_A(0)=F_B(0)=1`$ and zero first derivatives there. Removing the two countable exceptional sets from the directions in the theorem leaves infinitely many distinct lines with identical simple zeros. The one-variable functions on each line have exponential type since the bodies are bounded. Hadamard factorization, using the same genus-one canonical product for both, now gives

```math
F_A(sv)=e^{\alpha_v s+\beta_v}F_B(sv).
```

The values at zero force $`e^{\beta_v}=1`$, and the derivatives force $`\alpha_v=0`$.

Hence every homogeneous Taylor coefficient of $`F_A-F_B`$ vanishes on infinitely many distinct real lines in the plane. A nonzero homogeneous binary polynomial has only finitely many projective zeros. All coefficients therefore vanish, and the transforms coincide everywhere. Uniqueness of the Fourier transform identifies the uniform probability measures, whose supports are the original centered convex bodies. This proves the theorem. $`\square`$

## Sources

1. G. Bianchi, [The covariogram and Fourier–Laplace transform in $`\mathbb C^n`$](https://arxiv.org/pdf/1312.7816v2#page=2), Problem 2.
2. G. Bianchi, [The covariogram problem](https://people.dimai.unifi.it/bianchi/lavori/covariogram_survey14.pdf#page=22), Problem 3.24.
3. T. Kobayashi, [Asymptotic behaviour of the null variety for a convex domain in a non-positively curved space form](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/tk8-nullvar-1989.pdf#page=7), J. Fac. Sci. Univ. Tokyo 36 (1989), 389–478. See also [Definition 2.1.5](https://www.ms.u-tokyo.ac.jp/~toshi/texpdf/tk8-nullvar-1989.pdf#page=10) for the curvature assumption.
4. K. Ryadovkin and N. Filonov, [The set of zeros of the Fourier transform of the characteristic function of a symmetric convex domain](https://link.springer.com/article/10.1007/s10958-014-1823-1), J. Math. Sci. 198 (2014), 747–760.
5. S. Chen, [Solutions to Bianchi's covariogram problem and Kobayashi's Fourier zero-set problem for $`C^2_+`$ convex bodies](https://hexagonmath.org/pdf/2611.00679v2#page=3), Theorem 1.3, preprint (2026).
