# Exact all-coefficient positivity for dense triangle-free binary rank seven

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/p2l.md). Generation, the covering-list check and all 105 size/degree checks were replayed; see [REPLAY.md](REPLAY.md).

5 December 2026. Finite, computer-assisted proof in a dense range. Every coefficient of $`g_P`$ is nonnegative for every simple triangle-free binary rank-seven matroid with 50–64 elements. There are no larger simple triangle-free examples of rank seven. This establishes exact dense coverage including the cubic and quartic, complementing the existing all-size triangle-free quintic draft and the small-size catalogue.

## Why these matroids lie in the affine geometry

Let $`f`$ be the indicator of the represented point set in $`V=\mathbf F_2^7`$, of density $`\alpha>1/3`$, and normalize Fourier coefficients by averaging on $`V`$. Triangle-freeness and exclusion of zero imply there are no triples summing to zero, including any with a repeated element. Hence $`\sum_\gamma \widehat f(\gamma)^3=0`$, while $`\sum_{\gamma\ne0}\widehat f(\gamma)^2=\alpha-\alpha^2`$. It follows that some nontrivial coefficient is at most $`-\alpha^2/(1-\alpha)`$. The negative halfspace of that character contains at least $`\alpha|V|/[2(1-\alpha)]>|V|/4`$ points. If the zero halfspace contained a point of the matroid, translating the negative-half point set by it would give a disjoint translate within that halfspace, contradicting this size. Thus the whole matroid is contained in an affine hyperplane of 64 points whenever $`n\ge43`$. The elementary argument suffices for the stated range.

## Exhaust the omitted sets up to affine isomorphism

At sizes $`50`$ to $`64`$, omit $`0`$ to $`14`$ points from $`\mathrm{AG}(6,2)`$. The affine point–hyperplane incidence graph, with omitted points colored, is exact for isomorphism. The incidence determines affine dimensions, since a nonempty set spanning affine dimension $`k`$ lies in $`2^{6-k}-1`$ affine hyperplanes. Conversely affine isomorphisms preserve the incidence. A bijection preserving the rank data is affine because it preserves parallelograms (affine 2-planes on four points).

The generator begins with the empty omitted set, extends by one element per automorphism orbit, and retains a child only if its newly deleted point is in the orbit of the first canonical deletion from the child's omitted set. This canonical augmentation is complete: every nonempty omitted set has such a deletion, and reconstruction extends its canonical parent. It has no duplicate isomorphism classes by the corresponding inverse deletion/orbit rule. An independent covering-list check for $`0`$ through $`10`$ omitted points fixes an affine basis of the omitted set (one zero and standard basis directions), enumerates its remaining points, then deduplicates by hyperplane incidence. The counts agree.

## Integer coefficient checks

The dense evaluator lists true cyclic flats by ambient subspaces and their hyperplanes (a subset spans its ambient subspace and is cyclic precisely when every hyperplane of it misses at least two of the points). It evaluates the signed Ferroni chain formula by dynamic programming over coordinate caps. All 105 size/degree checks completed with zero negative coefficients. For $`n=50`$ the coordinatewise minima in degrees one to seven are

```math
(68020,\ 1100183,\ 5526004,\ 12383566,\ 13730092,\ 7301084,\ 1460718).
```

For $`n=64`$ the unique affine geometry has

```math
(177661,\ 3117852,\ 16847370,\ 40362480,\ 47708550,\ 27085320,\ 5832072).
```

These are integer counts, not numerical approximations. A conservative signed-sum bound fits in 64 bits: there are at most $`2^6\prod_{i=1}^{7}(2^i-1)=5{,}000{,}304{,}960`$ chains of proper matroid flats, each above test bounded by the maximum uniform word count $`901{,}149{,}480`$ through $`n=64`$. Their product is $`4{,}506{,}022{,}214{,}545{,}420{,}800<2^{63}-1`$. There is no circuit-enumeration cutoff on the dense score routine.

The size bound 64 follows since translation by any ground point gives a disjoint translate of the triangle-free ground set.
