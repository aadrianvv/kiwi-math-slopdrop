> **ID:** `R225` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2015
> **Target / Source:** [Plagne–Tringali, p. 202](https://www.impan.pl/shop/en/publication/transaction/download/product/91022#page=6); [Girard–Plagne, 2025, Conjecture 2](https://arxiv.org/pdf/2510.20412v1#page=7)
> **Verification Status:** ⬜ No Lean verification or computational proof
> **Scope & Prior-Work Credit:** Unrestricted-support limit in every fixed dimension for origin-symmetric convex bodies, including boxes. Every extremizer in a Euclidean ball eventually has simplex support. The prescribed-support box limit and Smith-form construction are prior; the ball claim is not for every radius.
> **Epistemic Status:** Proposed AI-assisted proof, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED (AI full read) · [report](../../../review/reports/r225.md)

---

# Fixed-dimensional Davenport limits and eventual simplex support for Euclidean balls

## Statement

Let $`C`$ be a compact convex body in $`\mathbb R^d`$, $`d\ge1`$, centrally symmetric about zero, with nonempty interior. Put $`X_M=MC\cap\mathbb Z^d`$ for $`M>0`$, and write $`B_M^{(d)}=\{v\in\mathbb Z^d:\|v\|_2\le M\}`$ for the Euclidean case. Write $`\mathsf D(X_M)`$ for the largest length of a nonempty minimal zero-sum word over $`X_M`$ (repetitions allowed, total zero, no nonempty proper subset of occurrences having total zero), and $`\mathsf D^{(j)}`$ for the corresponding maximum with exactly $`j`$ distinct letters. Define

```math
S(C)=\max_{u_0,\ldots,u_d\in C}
|\det(u_1-u_0,\ldots,u_d-u_0)|.
```

Thus $`S(C)`$ is $`d!`$ times the maximum inscribed simplex volume.

**Theorem 1.** For every fixed $`d`$ and $`C`$ as above,

```math
\mathsf D(X_M)\sim\mathsf D^{(d+1)}(X_M)\sim S(C)M^d
\qquad(M\to\infty).
```

In particular, writing $`H_n`$ for the maximum absolute determinant of an $`n\times n`$ sign matrix,

```math
\mathsf D([-M,M]^d\cap\mathbb Z^d)\sim H_{d+1}M^d.
```

**Theorem 2.** For every fixed $`d\ge2`$ and all sufficiently large $`M`$, every longest minimal zero-sum word in the Euclidean lattice ball $`B_M^{(d)}`$ has exactly $`d+1`$ distinct letters. In particular

```math
\mathsf D(B_M^{(d)})=\mathsf D^{(d+1)}(B_M^{(d)})
\sim \Delta_d M^d,\qquad
\Delta_d=\sqrt{(d+1)^{d+1}/d^d}.
```

Their scaled positions approach a regular simplex on the unit sphere up to orthogonal transformations, and the multiplicities are asymptotically equal.

## Prior work and what is new

The box assertion answers the unrestricted fixed-dimension limit question of [Plagne and Tringali, *The Davenport constant of a box*, p. 202, after Theorem 5](https://www.impan.pl/shop/en/publication/transaction/download/product/91022#page=6). The ball assertion gives the asymptotic and the **eventual** support equality in [Girard and Plagne, *The Davenport constant of balls and boxes*, Conjecture 2 of the 2025 preprint, p. 7](https://arxiv.org/pdf/2510.20412v1#page=7), [Conjecture 1 in the revision, p. 5](https://arxiv.org/pdf/2510.20412v2#page=5). It does not provide an effective threshold or prove equality for every radius $`M\ge\sqrt d`$.

[Girard and Plagne, revised ball paper, Theorems 2 and 5](https://arxiv.org/pdf/2510.20412v2#page=4) prove the prescribed-support ball asymptotics in dimensions two and three. Their [separate box paper, §2](https://arxiv.org/pdf/2610.16562v1#page=3) treats prescribed support in low dimensions. [TrureTuring](https://www.trureturing.org/research/girard-plagne-2026-box-davenport-limit/) reports the $`d+1`$-support box limit in general dimension, including a [Smith-form construction of primitive pencils](https://the-omega-institute.github.io/trureturing-mdbook/Library/Geometry/girardplagne2026boxes.html). We adapt that lower-bound mechanism below for a general symmetric body. The additional ingredient needed for the unrestricted question is the uniform upper bound, not a further restriction on support. An [AFTD report of 13 December 2026](https://rainwangphy.github.io/aftd-platform/blog/2026-12-13-op-197-4/) gives a stronger eventual exact result for the planar square. No separate claim for that case is made here. The [high-dimensional results of Kuhlmann, Oertel and Wengiel](https://arxiv.org/abs/2611.14140) concern a different growth regime.

## 1. The upper bound and a strict gap for degenerate ball limits

Apply [*A weighted determinant bound for minimal zero-sum words in fixed rank*](WEIGHTED.md), (1), with $`s=d`$, $`G=\mathbb Z^d`$, $`K=C\times\{1\}`$, and $`x_i=M`$ for every letter. Then $`D=1`$ in the notation of that theorem, and $`L(K)=S(C)`$ by subtracting one augmented column from the rest. We obtain

```math
\limsup\mathsf D(X_M)/M^d\le S(C).
```

In the cube, separate maximization over each coordinate of the augmented determinant yields vertices. Conversely a sign matrix can be normalized to last row all ones by column sign changes. Thus $`S([-1,1]^d)=H_{d+1}`$.

For the Euclidean unit ball $`C`$, append $`1/\sqrt d`$ to the vertices instead of $`1`$ and apply Hadamard. This gives

```math
S(C)\le\sqrt d(1+1/d)^{(d+1)/2}=\Delta_d
```

with equality for a regular simplex on the unit sphere. Such a simplex is obtained by centering the standard unit vectors in $`\mathbb R^{d+1}`$ about their average and rescaling them to length one in their $`d`$-dimensional span.

Moreover, if a sequence of words in these balls has scaled empirical limit spanning only a $`k`$-dimensional subspace, $`k<d`$, then (2) of the weighted theorem gives

```math
\limsup N/M^d\le\Delta_k,\qquad \Delta_0:=1.
```

Indeed, the inside determinant is that of an augmented $`k`$-ball, and the outside determinant is the maximum determinant of unit vectors in dimension $`d-k`$, equal to one. We have $`\Delta_k<\Delta_d`$: for positive real $`u`$, the logarithmic derivative of $`(u+1)^{u+1}/u^u`$ is $`\log(1+1/u)>0`$, and the ratio $`(u+1)^{u+1}/u^u`$ tends to one as $`u\downarrow0`$.

## 2. A primitive simplex lower bound

Fix any $`\epsilon>0`$ small. Approximate a maximizing simplex by rational interior points of $`C`$ with augmented determinant of absolute value at least $`S(C)-\epsilon`$, and with every $`d`$-column minor of their unaugmented matrix nonzero. This is possible by density and avoidance of finitely many proper algebraic hypersurfaces. By central symmetry we may change the signs of individual columns to make all signed cofactors in the final row have one sign. In fact changing column signs by factors $`\sigma_j`$ multiplies the $`i`$th signed cofactor by $`(\prod_j\sigma_j)\sigma_i`$. Taking $`\sigma_i`$ to be its original sign gives the assertion. This does not decrease the absolute augmented determinant, since it is now the sum of absolute cofactors.

Clear denominators so the chosen columns form an integer matrix $`A`$ divided by a fixed positive integer $`b`$. Use Smith normal form to write $`A=U[D_0\ \ 0]V`$ with unimodular $`U,V`$ and a nonsingular diagonal $`D_0`$. Set $`n=\lfloor M/b\rfloor`$ and

```math
A_n=U\left(n[D_0\ \ 0]+[0\ \ I_d]\right)V .
```

The last $`d`$ columns of the middle matrix form a triangular matrix with diagonal one, so the gcd of its maximal minors is one. The same holds for $`A_n`$ by unimodularity. We have $`A_n/M\to A/b`$; thus for large $`M`$ its columns belong to $`X_M`$, are distinct, and the signed cofactors obtained by adjoining the row of ones have a common strict sign. Their absolute values constitute the primitive integral positive relation. This relation gives a minimal zero-sum word since the real kernel is one-dimensional and the integral relation is primitive. Its length is the absolute augmented determinant, at least

```math
(S(C)-\epsilon-o(1))M^d.
```

Letting $`\epsilon\downarrow0`$ proves Theorem 1.

## 3. Eventual equality for the ball

Take any sequence of longest ball words with radii tending to infinity. By compactness, pass to a subsequence on which the scaled empirical probability measures converge. Their lengths are $`(\Delta_d+o(1))M^d`$ by Theorem 1, so the strict gap in §1 forces the limit to span $`\mathbb R^d`$. Apply the **nondegenerate limit theorem** in §§1–3 of [the accompanying ball argument](NONDEGENERATE.md), proved in arbitrary fixed dimension $`d\ge2`$. It gives $`d+1`$ distinct letters from the word forming a primitive positive circuit of length at least that of the original word plus the number of occurrences outside those letters. Maximality therefore excludes every other letter. The same theorem gives the claimed geometry and multiplicities. An infinite countersequence would admit just such a subsequence, proving the eventual assertion for **all** extremizers. $`\square`$

## Reproducibility

The proof dependencies are the [weighted theorem](WEIGHTED.md), its companion [*Bounded subset-sum reservoirs and a codimension reduction*](RESERVOIR.md), and for Theorem 2 the [nondegenerate limit theorem](NONDEGENERATE.md). No low-dimensional exceptional-case classification is used.

No computation or finite certificate is required. The exact value of $`H_{d+1}`$ need not be known to identify the limit.
