# Microscopic Poisson statistics can miss every power-scale anomaly at a prescribed shift

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r144.md)

[Zhiqin Tang and Qing-Long Zhou, §1.2 following Theorem 1.2](https://arxiv.org/pdf/2607.10773v2#page=3) ask whether $`\gamma`$-PPC implies weak $`\gamma`$-PPC and whether equidistribution can hold without weak $`\gamma`$-PPC. The example below answers both at once. Their Theorem 1.1 supplies the other direction of incomparability; equidistribution with weak failure alone can already be read off from their §4 blocks, as explained below.

On the unit circle, counting ordered pairs of distinct indices, write

```math
R_N(a,s,\delta)=N^{\delta-2}\#\{i\ne j\le N:\|x_i-x_j-a\|\le s N^{-\delta}\}.
```

The microscopic test uses $`\delta=1`$, and the weak tests use $`0<\delta<1`$. The target in each case is $`2s`$.

**Theorem.** Fix any nonzero shift $`\gamma`$. There exists an equidistributed sequence of distinct points with $`R_N(a,s,1)\to2s`$ simultaneously for **every** $`a\ne0`$ and $`s>0`$, yet

```math
\limsup_N R_N(\gamma,s,\delta)=\infty
\qquad (s>0,\ 0<\delta<1).
```

The construction also gives this divergence at $`-\gamma`$. It does not have ordinary PPC at zero.

## Background points

For independent uniform circle points $`U_i`$, almost surely $`R_n(a,s,1)\to 2s`$ uniformly in $`a`$ for each $`s>0`$. Here are details to handle the simultaneous quantifier. For fixed $`s`$ and $`n>2s`$ let $`H_{ij}=\mathbf1_{\|U_i-U_j-a\|\le s/n}-2s/n`$. For any positive integer $`q`$,

```math
\mathbb E\left(\sum_{i\ne j} H_{ij}\right)^{2q}=O_{s,q}(n^q).
```

Represent a monomial by the directed multigraph of its $`2q`$ factors. A vertex of degree one kills the expectation by conditioning. With $`v`$ vertices and $`c`$ connected components of the underlying graph, bound factors off a spanning forest by one, and integrate the remaining absolute factors from leaves inward, paying at most $`4s/n`$ per forest edge. There are $`O_q(n^v)`$ labelings for each of finitely many patterns. The contribution is $`O_{s,q}(n^c)`$, and $`c\le q`$ because each surviving component has at least two edges.

Use $`q=5`$ on the $`n^2`$-point grid of shifts. For each positive tolerance the probability of any deviation larger than that tolerance after dividing by $`n`$ is $`O_s(n^{-3})`$ with tolerance-dependent constant. Borel–Cantelli gives the limit there for rational radii and then for all shifts and positive radii by squeezing between nearby rational radii at a nearest grid point. Also, almost surely, every interval of length $`O(1/n)`$ contains $`O(\log n)`$ of the first $`n`$ background points. This follows by the binomial tail bound $`(e/m)^m`$ at $`m=\lceil4\log n\rceil`$ on each of $`n`$ equal cells and Borel–Cantelli. Choose the countably many deterministic exceptional points below first. Then fix a realization with the preceding properties and equidistribution, avoiding those points and all coincidences.

## Two clusters

For all sufficiently large $`k`$ put $`N_k=2^k`$, $`m_k=\lfloor N_k/k^2\rfloor`$, $`h_k=k^2/N_k`$. Reserve the final $`2m_k`$ positions through $`N_k`$ for two groups of $`m_k`$ exceptional points, respectively in $`(-h_k/10,0)`$ and $`(\gamma+h_k,\gamma+1.1h_k)`$ modulo one. Choose all these points distinct. Fill the unreserved positions from the background in order.

Through $`N`$ there are $`O(N/(\log N)^2)`$ exceptional points by geometric summation, so equidistribution persists. The background pairs alone pass every microscopic test by squeezing, since their number of points is $`n\sim N`$ and the radius $`s/N`$ is $`(sn/N)/n`$. Mixed pairs contribute $`o(N)`$ before normalization by the interval occupancy bound.

Fix $`a\ne0`$ and $`s>0`$. Except for pairs involving finitely many early exceptional points, differences between exceptional points can approach only $`0,\gamma,-\gamma`$. The early points contribute $`o(N)`$ pairs with exceptional points. Within either group type the tail differences are near zero. For opposite types in stages $`i,j`$, a difference in the positive orientation equals

```math
\gamma+h_j+O((h_i+h_j)/10)
```

where $`j`$ indexes the second type. Because of the chosen sides of the two intervals, the offset is at least $`h_j`$ and tends uniformly to zero as $`\min(i,j)\to\infty`$. Whenever a point from stage $`j`$ is present, $`N\ge N_j/2`$, so $`Nh_j\ge j^2/2`$. Thus these tail pairs miss the microscopic window even for $`a=\pm\gamma`$, including $`\gamma=1/2`$. This proves all asserted microscopic limits.

At $`N=N_k`$ the $`m_k^2`$ ordered pairs between the two new clusters in the positive orientation lie within $`1.2h_k`$ of $`\gamma`$, eventually less than $`sN_k^{-\delta}`$ for every fixed $`s>0`$ and $`0<\delta<1`$. Their normalized contribution is asymptotic to $`N_k^\delta/k^4`$, proving divergence. For the assertion about zero, the first cluster at stage $`k`$ fits in $`O(k^2)`$ intervals of length $`1/N_k`$. Cauchy–Schwarz gives $`\gg m_k^2/k^2`$ ordered distinct pairs there, much larger than $`N_k`$.

The shift exclusions above are pointwise in the shift on the same realization. Uniform convergence over all nonzero shifts is neither claimed nor possible for these examples.

## Prior work and what is new

[Hauke and Zafeiropoulos, Theorem 4](https://arxiv.org/pdf/2404.16542#page=4) separate the microscopic properties at two shifts. [Tang and Zhou, §4](https://arxiv.org/pdf/2607.10773v2#page=10) separate the weak properties at two shifts. An elementary consequence of their blocks, rather than a new claim here, is equidistribution with failure of one weak test if repetitions are allowed. For a fixed $`\delta`$, put $`K_j=\lfloor j^{\delta/(1-\delta)}\rfloor`$. At $`M_j=2jK_j`$, take $`j`$ copies each of $`U_i`$ and $`U_i+\gamma`$ for $`i\le K_j`$. Realize these nested **multisets** by appending differences. Equidistribution follows at these prefixes from that of $`U_i`$ and then everywhere since $`M_{j+1}/M_j\to1`$. The $`j^2K_j`$ exact oriented pairs at shift $`\gamma`$ alone contribute $`M_j^{\delta-2}j^2K_j\to2^{\delta-2}`$, too large for small $`s`$. But those pairs also spoil the microscopic test there.

The extra point here is to retain the microscopic limits at **every fixed nonzero shift** with distinct points, while forcing divergence at the prescribed shift on every weaker power scale. This is one counterexample, not separate constructions for the two questions. No numerical calculation is needed.
