> **R189 · Quantitative companion** · [Original theorem](PROOF.md) · [Integer shears](SHEARS.md) · [Review of this bound](../../../review/notes/r189-small-peels.md)
>
> Proposed AI-assisted proof, not peer-reviewed. This is an existence bound, not an assertion about algorithmic output or running time.

# Smaller Gaussian peels for simultaneous lattice reduction

## Statement

For a basis $`\mathcal B=(b_1,\ldots,b_n)`$ of a rank-$`n`$ Euclidean lattice in its real span, let $`(b_1^*,\ldots,b_n^*)`$ denote the dual basis and put

```math
 S(\mathcal B)=\max_{1\le i\le n}\|b_i\|\,\|b_i^*\|.
```

**Theorem.** For every $`\epsilon>0`$ there exists $`C_\epsilon`$ such that every Euclidean lattice of every rank $`n\ge1`$ has a basis with

```math
 \boxed{S(\mathcal B)\le C_\epsilon n^{16+\epsilon}} .
```

More precisely, for each fixed $`0<\beta\le1/10`$ one can achieve

```math
 S(\mathcal B)\le C_\beta
 n^{16+4\beta}\big(\log(n+2)\big)^{2(1+\beta)/\beta}.
```

For $`\beta=1/10`$ this gives $`O(n^{82/5}\log^{22}(n+2))`$. No uniformity is claimed as $`\epsilon`$ or $`\beta`$ tends to zero.

## Prior work and what changes

[Seysen (1993)](https://doi.org/10.1007/BF01202355) obtained a quasipolynomial bound. The [original proof of R189](PROOF.md) addresses the polynomial possibility raised by [Bennett, Dadush and Stephens-Davidowitz, §1.3](https://arxiv.org/pdf/1605.03613v3#page=5). We retain the matched primal and dual construction and the [same integer shears](SHEARS.md). Here the winding estimate uses the two Gaussian masses together, allowing shorter vectors. We also decrease the radius more slowly and use [Regev and Stephens-Davidowitz's reverse Minkowski theorem](https://arxiv.org/pdf/1611.05979v6#page=2) to initialize the masses. This is a quantitative improvement of the same existence theorem, not a claim of an optimal exponent.

Equation numbers (1)–(12) refer to [the original proof](PROOF.md), whose elementary Gaussian identities we use. All changed estimates are given here. Logarithms are natural unless a base is displayed.

## 1. A smaller peel

Fix $`\beta`$ as above. Let $`L`$ have rank $`h`$, covolume $`D`$ and dual $`L^*`$. Write

```math
 \theta_a(J-y)=\sum_{x\in J}\exp(-\pi\|x-y\|^2/a^2).
```

Take

```math
 \begin{gathered}
 D\ge1/10,\qquad 0<\sigma\le\min\{2^{-13},(\log(h+2))^{-1/\beta}\},\\
 \theta_\sigma(L)\le2,\qquad \theta_\sigma(L^*)\le2,\\
 4\sigma^{-1-\beta}\le B\le200\sigma^{-1-\beta},\qquad
 s=\sigma e^{-2/h},\qquad g=B\sqrt{h/(2\pi)}.
 \end{gathered}
```

**Peeling lemma.** For all sufficiently large $`h`$ depending only on $`\beta`$, there is a primitive $`v\in L`$ such that

```math
 g/2\le\|v\|\le2g,\qquad \theta_s(\pi_v L)<2,
```

where $`\pi_v`$ is orthogonal projection along $`v`$. The dual mass at $`s`$ stays at most two by restriction to $`L^*\cap v^\perp`$.

### 1.1. Sampling and the winding integral

Put $`Z=\theta_B(L)`$. Poisson summation and the dual mass bound give $`D\le2\sigma^{-h}`$ and $`Z\ge (B\sigma)^h/2`$. Sample $`v\ne0`$ with weights $`e^{-\pi\|v\|^2/B^2}/\|v\|`$. By (8) their sum is at least

```math
 \frac Zg(1-1/Z)^{3/2}.
```

The factor in parentheses is $`1+O(e^{-ch})`$ since $`B\sigma\ge4`$.

The failure probability for the shell $`[g/2,2g]`$ is exponentially small, uniformly in $`\sigma`$. Indeed the upper tail, compared with the Gaussian of radius $`\sqrt2 B`$, contributes $`O(e^{-h}2^{h/2})`$. For the lower tail, shells $`g/2^{j+1}<\|v\|\le g/2^j`$ with $`j\ge1`$ and $`B/2^j\ge1/\sigma`$ contain at most $`2e^{h/2}2^{-jh} Z`$ vectors by (1) and the dual mass bound. Their total probability is at most a constant times $`e^{h/2}\sum_{j\ge1}2^{-j(h-1)}`$. All remaining vectors below the shell have norm at most $`\sqrt{h/(2\pi)}/\sigma`$. Each nonzero length is at least $`c_0\sigma`$, where $`c_0=\sqrt{\log 2/\pi}`$, by counting opposite vectors in the mass at $`\sigma`$. Comparing the count with $`e^{h/2}\theta_{1/\sigma}(L)`$ bounds the remaining probability by

```math
 O\left(\frac g\sigma e^{h/2}(B\sigma)^{-h}\right)
 \le O\left(\sqrt h\,(e^{1/2}/4)^h\sigma^{\beta h-2-\beta}\right).
```

The exponent of $`\sigma`$ is nonnegative for large $`h`$ at fixed $`\beta`$.

Write $`k(v)=[L\cap\mathbb R v:\mathbb Z v]`$. For $`|\tau|\le1/2`$ define

```math
 E(\tau)=\sum_{v,x\in L}
 \exp\left[-\pi\left(\frac{\|v\|^2}{B^2}+
                    \frac{\|x-\tau v\|^2}{s^2}\right)\right].
```

The all-windings identity (9) traverses $`k(v)`$ longitudinal periods and the sampling weight cancels $`\|v\|`$. Including $`v=0`$ on the upper-bound side gives (10):

```math
 \mathbb E\big[k(v)\theta_s(\pi_v L)\big]\le
 (1+O(e^{-ch}))\sqrt{\frac{h}{2\pi}}\,
 \frac Bs\int_{-1/2}^{1/2}\frac{E(\tau)}Z\,d\tau.
```

For any relatively prime integers $`(a,b)`$ put $`X=(a^2+(B/s)^2(b-\tau a)^2)^{1/2}`$. Completing this pair to a unimodular change of coordinates, summing the shifted Gaussian in the first coordinate and using Poisson summation gives (11):

```math
 \frac{E(\tau)}Z\le X^{-h}\theta_{X/B}(L^*)\theta_{sX}(L).
```

These identities impose no relation between $`B`$ and $`\sigma`$ other than positivity.

### 1.2. Interpolation retaining both determinants

Set $`\ell=\log_2(1/\sigma)`$, $`M=\lceil4\ell\rceil`$. By (3) the logs of the masses are convex on the grid of radii $`2^{j/2}\sigma`$ for $`0\le j\le M`$. The last radius $`R=2^{M/2}\sigma`$ is at least $`1/\sigma`$, so (1) bounds the last masses by $`2R^h/D`$ and $`2R^hD`$, respectively. Interpolating from the upper bound $`2`$ at the first radius gives

```math
 \theta_{\sigma Y}(L)\le 2Y^p,\qquad
 \theta_{\sigma Y}(L^*)\le 2Y^q
 \quad (Y=2^{j/2}),
```

where

```math
 p=h(1-2\ell/M)-(2/M)\log_2 D,\qquad
 q=h(1-2\ell/M)+(2/M)\log_2 D.
```

Write $`p_+=\max(p,0)`$. From $`1/10\le D\le2\sigma^{-h}`$ we have

```math
 p\ge-2/M,\qquad q\ge h/2-2\log_2(10)/M\ge0.49h,\qquad
 p_++q-h\le (h+2)/M
```

for large $`h`$, since $`0\le M-4\ell<1`$. Both $`p_+`$ and $`q`$ are $`O(h)`$. Rounding up to the next grid point thus gives, for $`1\le Y\le\sigma^{-2}`$,

```math
 \theta_{\sigma Y}(L)\le C^h Y^{p_+},\qquad
 \theta_{\sigma Y}(L^*)\le C^h Y^q.
```

We also need the sharper **constant** at grid points when $`Y`$ is small. Using only the lower bound $`D\ge1/10`$ in the primal endpoint estimate gives (6),

```math
 \theta_{\sigma Y}(L)\le20Y^{0.51h}\quad(Y=2^{j/2},\ 0\le j\le M),
```

because $`M\ge52`$ and $`1-2\ell/M\le1/2+1/(2M)`$.

### 1.3. Outside the central interval

For $`s/B<|\tau|\le1/2`$ minimize $`X`$ over nonzero integral pairs. A minimizer is primitive. As in the original §2.3, checking $`a=0, |a|=1, |a|\ge2`$ gives the lower bound, and Minkowski's theorem for a square in the transformed two-dimensional lattice gives the upper one:

```math
 \sqrt2\le X\le\sqrt{2B/s}\le\sigma^{-2}.
```

The last inequality holds for large $`h`$: $`2B/s\le400e^{2/h}\sigma^{-2-\beta}`$ and $`\sigma\le2^{-13}`$.

**First range: $`X\le B\sigma`$.** Here $`\theta_{X/B}(L^*)\le2`$. Split this range into $`[\sqrt2,2]`$ and $`[2^j,2^{j+1}]`$ for $`j\ge1`$, intersected with the range. For a nonempty interval let $`T`$ and $`Y`$ denote its original lower and upper endpoints. Then

```math
 Y\le2B\sigma\le400\sigma^{-\beta}\le2\sigma^{-2},\qquad
 Ys/B\le2\sigma^2<1.
```

Consequently $`a=0`$ is impossible for a pair giving $`X\le Y`$. Taking the sign so $`1\le a\le Y`$, there are $`O(a)`$ possible $`b`$ for each $`a`$ and each interval in $`\tau`$ has length at most $`2Ys/(aB)`$. Hence the set where $`X\le Y`$ has measure $`O(Y^2s/B)`$. On the interval itself, (1) and the grid bound give

```math
 X^{-h}\theta_{sX}(L)\le T^{-h}\theta_{\sigma T}(L)\le20T^{-0.49h}.
```

Here $`T`$ is a grid point with $`T\le\sigma^{-2}`$. The measure estimate cancels $`B/s`$ in the expectation. Since $`Y\le2T`$, the total contribution is at most a constant times

```math
 \sqrt h\left((\sqrt2)^{2-0.49h}
             +\sum_{j\ge1}2^{j(2-0.49h)}\right)=O(e^{-ch}).
```

**Second range: $`X>B\sigma`$.** The old claim $`X/B\le\sigma`$ is not used here. Both $`X`$ and $`X/(B\sigma)`$ belong to $`[1,\sigma^{-2}]`$, since $`B\sigma\ge4`$. Using the two interpolations in (11) gives

```math
 \frac{E(\tau)}Z
 \le C^{2h} X^{p_++q-h}(B\sigma)^{-q}
 \le C_1^h\sigma^{0.49\beta h}.
```

Indeed $`\log_2 X\le M/2`$ bounds the middle power by $`2^{(h+2)/2}`$. Using interval length at most one, the expectation contribution is

```math
 O\left(C_1^h\sqrt h\,\sigma^{0.49\beta h-2-\beta}\right)
 =O_\beta(e^{-c_\beta h}).
```

For sufficiently large $`h`$ the exponent of $`\sigma`$ is at least $`0.24\beta h`$, and $`\sigma^\beta\le1/\log(h+2)`$. This establishes uniformity even for arbitrarily small $`\sigma`$.

### 1.4. The central interval

For $`|\tau|\le s/B`$ use $`(a,b)=(1,0)`$, put $`u=B\tau/s`$ and $`y=1+u^2=X^2`$. By (5),

```math
 1\le\theta_{X/B}(L^*)\le1+2^{1-(B\sigma/X)^2}
 \le1+2^{1-8\sigma^{-2\beta}}=1+O(h^{-2})
```

since $`\sigma^{-2\beta}\ge\log^2(h+2)`$. Thus up to a **multiplicative** $`1+O(h^{-2})`$, the central contribution is bounded by the following version of (12):

```math
 \sqrt{\frac h{2\pi}}\int_{-1}^1 y^{-h/2}
 \sum_{z\in L} e^{-A l_z/y}\,du,\qquad
 l_z=\pi\|z\|^2/\sigma^2,\qquad A=e^{4/h}.
```

For $`l_z>0.4h`$, compare with $`\sum_z e^{-l_z/2}=\theta_{\sqrt2\sigma}(L)`$. Since $`A\ge1`$ the integrand without the leading constant is at most

```math
 20\exp\left(h\left[-\tfrac12\log y-0.4/y+0.2+0.255\log2\right]\right)
```

for those terms by the grid estimate. The bracket decreases on $`[1,2]`$ and at one is less than $`-0.02`$. This tail is exponentially small.

For $`l=l_z\le0.4h`$ extend the integral to $`\mathbb R`$ term by term. As in the original §2.4, the normalization of $`y^{-h/2}`$ including the leading constant is

```math
 \sqrt{h/2}\frac{\Gamma((h-1)/2)}{\Gamma(h/2)}
 \le \sqrt{h/(h-2)}.
```

Under the normalized law $`V=u^2/(1+u^2)`$ has the beta distribution with parameters $`1/2,(h-1)/2`$. Expanding the exponential, its moments $`(1/2)_j/(h/2)_j`$ with rising factorials give

```math
 \mathbb E e^{AlV}\le (1-2Al/h)^{-1/2}
```

by $`(h/2)_j\ge(h/2)^j`$. With $`x=l/h\le0.4`$ and $`1+4/h\le A\le1.001`$ for large $`h`$,

```math
 \frac{\mathbb E e^{-Al/y}}{e^{-l}}
 \le \exp\big(-(A-1)l-\tfrac12\log(1-2Ax)\big)
 \le \exp(\phi(x)),\qquad
 \phi(x)=-4x-\tfrac12\log(1-2.002x).
```

On $`[0,0.02]`$ its derivative is at most $`-4+1.001/0.95996<-2.95`$. On $`[0.02,0.4]`$ convexity bounds $`\phi`$ above by the larger endpoint value, at most $`-0.059`$ by the derivative estimate and $`\phi(0.4)<-0.79`$. For $`z\ne0`$ we have $`l_z\ge\log 2`$, so both ranges give an upper bound $`2^{-2.95/h}`$ for this ratio when $`h`$ is sufficiently large. The zero vector has ratio one; the nonzero terms have $`\sum_{z\ne0}e^{-l_z}\le1`$.

Combining **all** errors, including the central dual mass and the off-central integrals, yields

```math
 \begin{aligned}
 \mathbb E[k(v)\theta_s(\pi_v L)]
 &\le (1+O(h^{-2}))\sqrt{h/(h-2)}(1+2^{-2.95/h})
     +O_\beta(e^{-c_\beta h})\\
 &= 2-\frac{2.95\log 2-2}{h}+O_\beta(h^{-2})\\
 &\le 2-\frac{1}{100h}
 \end{aligned}
```

for all sufficiently large $`h`$ depending only on $`\beta`$, since $`2.95\log2-2>0.04`$. The sampled quantity is at least one, hence the probability that it is strictly below two is at least $`1/(100h)`$. This exceeds shell failure. Such a vector in the shell has $`k(v)=1`$ and projected mass strictly below two. This proves the lemma.

## 2. Matched recursion and the exponent

### 2.1. Initialization

Use the stable-factor decomposition in [§4 of the original proof](PROOF.md). Its normalized factors have determinant one and every sublattice has covolume at least one in its span. Their original scale factors are nondecreasing. For a factor of rank $`r\le n`$, the [reverse Minkowski theorem, Theorem 1.2](https://arxiv.org/pdf/1611.05979v6#page=2) gives Gaussian mass at most $`3/2`$ at radius $`1/[10(\log r+2)]`$. Its dual has the same bound because the dual of a stable lattice is stable by [Proposition 2.5(i)](https://arxiv.org/pdf/1611.05979v6#page=13). Start every normalized factor with

```math
 \sigma_0=\min\{2^{-13},[10(\log(n+2)+2)]^{-1/\beta}\}.
```

This is no larger than either the reverse Minkowski radius or the cap of the peeling lemma at rank $`r`$. The cap stays valid as ranks and radii decrease.

### 2.2. One matched pair

Take $`h_0=h_0(\beta)\ge4`$ so all large-rank estimates hold from $`h_0`$ on. Begin a pair at rank $`h\ge h_0+2`$ with both masses at most two at radius $`\sigma`$ and $`D\in[1/2,2]`$. First use $`B=32\sigma^{-1-\beta}`$, giving a primitive $`v`$ of length $`a_v`$. Set $`L'=\pi_v L`$ and $`\sigma'=\sigma e^{-2/h}`$. Both masses of $`L'`$ are at most two at $`\sigma'`$. The projected covolume is $`D/a_v`$ by primitivity. Thus the intermediate dual input has

```math
 \det((L')^*)=a_v/D\ge(B/4)\sqrt{h/(2\pi)}>1/10.
```

For its rank $`h-1`$, choose

```math
 B'=\frac{a_v}{D}\sqrt{\frac{2\pi}{h-1}},\qquad
 \frac{B'}B\in[1/4,4]\sqrt{\frac h{h-1}}\subset[1/4,5].
```

In particular $`B'(\sigma')^{1+\beta}`$ lies between $`8 e^{-2(1+\beta)/h}`$ and $`160`$, hence in $`[4,200]`$ since $`h\ge4`$.

Applying the lemma to $`(L')^*`$ gives a primitive dual vector $`w`$ of length $`a_w\in[a_v/(2D),2a_v/D]`$. As in the original §3, set

```math
 L''=L'\cap w^\perp,\qquad \sigma''=\sigma'e^{-2/(h-1)}.
```

Its dual is $`\pi_w((L')^*)`$. The next two mass bounds follow from the lemma and restriction from $`L'`$. Primitivity makes the spacing between layers in $`L'`$ equal to $`1/a_w`$, so

```math
 \det L''=D a_w/a_v\in[1/2,2].
```

Lifting a basis from the kernel and projection gives Gram–Schmidt lengths $`a_v`$, the list for $`L''`$, and $`1/a_w`$ in that order. There is no rescaling of $`L''`$.

### 2.3. Bounded ranks and the total radius loss

Stop in rank $`1\le h\le h_0+1`$ and choose successive shortest nonzero projected vectors, lifting each to the input lattice. They are primitive at each step. For every projected suffix $`P`$ of rank $`j`$ its dual is a sublattice of the current dual, so $`\lambda_1(P^*)\ge c_0\sigma`$ by the mass bound at the stopping radius. Applying Minkowski's theorem on a cube to $`P`$ and $`P^*`$ gives

```math
 \lambda_1(P)\le\sqrt j\,(\det P)^{1/j}
 \le j/(c_0\sigma).
```

For consecutive shortest lengths $`a,b`$, reduce a lift of the second vector modulo the first, leaving a component at most $`a/2`$. Then $`a^2\le b^2+a^2/4`$. The first length at the stop is at least $`c_0\sigma`$, and there are at most $`h_0`$ consecutive transitions. Every length at the stop is therefore in

```math
 \left[c_0(\sqrt3/2)^{h_0}\sigma,\ \frac{h_0+1}{c_0\sigma}\right].
```

This includes rank one; an empty residual contributes no lengths.

The radius loses the factor $`e^{-2/j}`$ at most once at each rank $`j`$ in any one normalized factor. Hence all radii satisfy

```math
 \sigma\ge \sigma_0\exp\left(-2\sum_{j=1}^n1/j\right)
 \ge e^{-2}\sigma_0 n^{-2}
 \gg_\beta n^{-2}(\log(n+2))^{-1/\beta}.
```

A matched pair has $`a_v,a_w`$ comparable to $`\sqrt h\,\sigma^{-1-\beta}`$. Consequently all normalized Gram–Schmidt lengths **and their reciprocals**, including at the stop, are bounded by

```math
 T=C_\beta n^{5/2+2\beta}(\log(n+2))^{(1+\beta)/\beta}.
```

### 2.4. Integer shears

Restoring the nondecreasing scales and concatenating the lists gives earlier-to-later ratio $`\max_{i\le j}g_i/g_j\le T^2`$ for the resulting Gram–Schmidt lengths. The [integer-shear lemma](SHEARS.md) bounds each entry of the adjusted unitriangular factor and its inverse by $`2(n+1)^5`$. The primal column uses only earlier or equal lengths and the dual column only later or equal reciprocal lengths. Therefore the adjusted basis satisfies

```math
 S(\mathcal B)\le4n(n+1)^{10}T^2
 =O_\beta\left(n^{16+4\beta}(\log(n+2))^{2(1+\beta)/\beta}\right).
```

Taking $`\beta=\min\{1/10,\epsilon/8\}`$ leaves $`4\beta\le\epsilon/2`$. Absorb the fixed logarithmic power into $`O_\epsilon(n^{\epsilon/2})`$. This proves the theorem. $`\square`$

## Dependencies and scope

The local [base proof](PROOF.md) and [shear lemma](SHEARS.md), together with the cited reverse Minkowski theorem, supply the required inputs. The slower-loss beta estimate from the intermediate calculation is included in §1.4 so the argument does not require another draft. No computation is needed. The [shear replay](checks/REPLAY.md) tests finite examples only, not these estimates or any running time.
