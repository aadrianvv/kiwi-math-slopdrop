# R189: separate review of the quantitative improvement

**14 December 2026 · VERIFIED (internal AI full read) · One result, unchanged method badge.** This review covers the [smaller-peel companion](../../results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/SMALL-PEELS.md). The [original review](../reports/r189.md) concerns the [base proof](../../results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/PROOF.md) with exponent $`1441`$. That verdict alone did not check the stronger exponent. Neither review is a specialist report or a Lean verification.

## 1. Exact scope

For each fixed $`\epsilon>0`$ and every rank-$`n`$ Euclidean lattice, $`n\ge1`$, there is a basis and dual basis with

```math
 S(\mathcal B)=\max_i\|b_i\|\|b_i^*\|\le C_\epsilon n^{16+\epsilon}.
```

The constant is independent of the lattice, its covolume, its ambient realization and $`n`$, but may depend on $`\epsilon`$. The proof also supplies an explicit family of estimates: for each fixed $`0<\beta\le1/10`$ the bound is

```math
 O_\beta\left(n^{16+4\beta}(\log(n+2))^{2+2/\beta}\right).
```

At $`\beta=1/10`$ this gives power $`82/5`$ with logarithmic power $`22`$. The argument does **not** give $`O(n^{16})`$, a sharp exponent, an exponent for the sum of squared products identical to the one for the maximum, or an algorithmic guarantee. No uniform limiting operation in $`\beta`$ is taken.

## 2. Mathematical audit

I read the pinned [smaller-peel draft](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/427ad6c2eb2c544fc1dd1e6f3753d80aa2b0f319/research/seysen-unitriangular/SMALL-PEELS.md), [intermediate exponent calculation](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/427ad6c2eb2c544fc1dd1e6f3753d80aa2b0f319/research/seysen-unitriangular/EXPONENT-30.md), [full reduction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/427ad6c2eb2c544fc1dd1e6f3753d80aa2b0f319/research/seysen-unitriangular/FULL-REDUCTION.md) and [integer-shear proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/427ad6c2eb2c544fc1dd1e6f3753d80aa2b0f319/research/seysen-unitriangular/PROOF.md) together, then checked the combined argument against the locally linked [proof](../../results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/PROOF.md) and [shear lemma](../../results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/SHEARS.md). In particular, the old hypothesis $`\sigma\le1/h`$ and the old global bound $`X/B\le\sigma`$ cannot simply be reused. The checks below use the new cap and a split at $`X=B\sigma`$.

**Shell and winding.** The biased normalization is at least $`(Z/g)(1-1/Z)^{3/2}`$, with $`Z\ge(B\sigma)^h/2`$. The two larger shell estimates need only the two masses and $`B\sigma\ge4`$. The remaining lower tail costs at most a constant times

```math
 \sqrt h\,(e^{1/2}/4)^h\,\sigma^{\beta h-2-\beta}.
```

For fixed $`\beta`$ this is uniformly exponentially small. The identity (9) averages over exactly the index number of longitudinal periods. The weighting cancels the vector length. The unimodular change of variables in (11) preserves the two-variable determinant, and all the mass comparisons in that identity are independent of the relation between $`B`$ and $`\sigma`$.

**Two interpolations.** The endpoints at $`R=2^{M/2}\sigma\ge1/\sigma`$ are bounded by $`2R^h/D`$ and $`2R^h D`$, not by two equal determinant-free estimates. For $`\ell=\log_2(1/\sigma)`$ and $`M=\lceil4\ell\rceil`$, the exponents are $`h(1-2\ell/M)\mp(2/M)\log_2D`$. The determinant bounds give $`p\ge-2/M`$ and $`q\ge h/2-2\log_2(10)/M`$. Consequently truncating the first exponent at zero still gives $`p_++q-h\le(h+2)/M`$. Rounding up costs at most $`C^h`$. That cost is used only when the product of both estimates has enough decay. In the first range and in the central tail the constant $`20`$ at the **actual** grid points is needed and follows separately from $`M\ge52`$.

**Noncentral integral.** The binary minimum satisfies $`\sqrt2\le X\le\sqrt{2B/s}\le\sigma^{-2}`$ by $`2B/s\le400e^{2/h}\sigma^{-2-\beta}`$. In the part $`X\le B\sigma`$, the upper endpoint $`Y`$ of any intersecting uncut dyadic bin satisfies $`Y\le2B\sigma\le400\sigma^{-\beta}\le2\sigma^{-2}`$ and $`Ys/B\le2\sigma^2<1`$. Thus the denominator-zero case is excluded and the union of the candidate intervals has length $`O(Y^2s/B)`$, including the bin containing $`B\sigma`$. The primal estimate at the lower grid endpoint $`T`$ gives $`20T^{-0.49h}`$. The resulting geometric sum absorbs the remaining square-root prefactor. In the part $`X>B\sigma`$ both scaled arguments lie in $`[1,\sigma^{-2}]`$, and $`X^{p_++q-h}\le2^{(h+2)/2}`$. Even after the full expectation prefactor the bound is

```math
 O(C_1^h\sqrt h\,\sigma^{0.49\beta h-2-\beta}).
```

The exponent is eventually at least $`0.24\beta h`$, so $`\sigma^\beta\le1/\log(h+2)`$ gives uniform exponential decay.

**Central integral.** The opposite mass contributes a relative error at most $`2^{1-8\sigma^{-2\beta}}=O(h^{-2})`$. The large-energy tail exponent is maximized at $`y=1`$ where it is $`-0.2+0.255\log2<-0.02`$. For energies $`l\le0.4h`$ the beta moments are $`(1/2)_j/(h/2)_j`$ and the gamma factor is at most $`\sqrt{h/(h-2)}`$. With $`A=e^{4/h}\le1.001`$, the log of the ratio to $`e^{-l}`$ is bounded by $`\phi(l/h)`$ from the companion. The derivative bound $`-4+1.001/0.95996<-2.95`$, convexity on the remaining interval and $`\phi(0.4)<-0.79`$ give $`2^{-2.95/h}`$ for every nonzero vector. The zero term has ratio one. The final expansion **after** multiplying by $`1+O(h^{-2})`$ and adding the outer errors is

```math
 2-(2.95\log2-2)/h+O_\beta(h^{-2}).
```

Since $`2.95\log2-2>0.04`$, the expectation is at most $`2-1/(100h)`$ for large rank. The sampled quantity is at least one, so the probability of a value strictly below two is at least $`1/(100h)`$; the shell failure probability is smaller. Strict inequality rules out every index above one.

**Matched steps.** For $`D\in[1/2,2]`$ and $`B=32\sigma^{-1-\beta}`$ the first shell gives intermediate dual determinant $`a_v/D\ge(B/4)\sqrt{h/(2\pi)}>1/10`$. In rank $`h-1`$, $`B'/B\in[1/4,4]\sqrt{h/(h-1)}\subset[1/4,5]`$. The new product $`B'(\sigma')^{1+\beta}`$ belongs to $`[8e^{-2(1+\beta)/h},160]\subset[4,200]`$ for $`h\ge4`$. The radius cap relaxes as the rank falls. Primitivity on the dual side gives the exact layer spacing $`1/a_w`$ and restores the determinant to $`D a_w/a_v\in[1/2,2]`$ without changing the residual scale.

**Termination and accounting.** At bounded rank the elementary upper and lower bounds are $`(h_0+1)/(c_0\sigma)`$ and $`c_0(\sqrt3/2)^{h_0}\sigma`$, respectively: the dual of each successive projection is a sublattice of the stopping dual, and reduction of the next lift gives $`a^2\le b^2+a^2/4`$. Thus no growing power of $`1/\sigma`$ comes from the stop. Each rank contributes $`e^{-2/j}`$ at most once within a normalized factor. The minimum radius is at least $`e^{-2}\sigma_0 n^{-2}`$, so lengths and reciprocals are bounded by $`O_\beta(n^{5/2+2\beta}\log^{1+1/\beta}(n+2))`$. Nondecreasing factor scales cost only the square of that bound. In the shear argument the even-offset recurrence divides by a first-superdiagonal parameter at least one, and the six-factor bounds apply to both $`W`$ and its inverse. The additional factor is $`4n(n+1)^{10}`$, producing power $`16+4\beta`$ and logarithmic power $`2+2/\beta`$. Taking $`\beta=\min\{1/10,\epsilon/8\}`$ leaves at least $`\epsilon/2`$ of power to absorb this fixed logarithmic factor.

## 3. External inputs

- [Regev and Stephens-Davidowitz, Theorem 1.2, p. 2](https://arxiv.org/pdf/1611.05979v6#page=2) gives mass at most $`3/2`$ at radius $`1/[10(\log r+2)]`$ when every sublattice has determinant at least one in dimension $`r`$. Their Gaussian normalization agrees with the present one. [Proposition 2.5(i), p. 13](https://arxiv.org/pdf/1611.05979v6#page=13) makes the same result applicable to the dual of a normalized stable factor. I checked both statements. This initialization is an **additional input** relative to the original exponent-$`1441`$ proof.
- [Bennett, Dadush and Stephens-Davidowitz, pp. 3–5](https://arxiv.org/pdf/1605.03613v3#page=3) use the maximum of paired primal and dual lengths and ask about polynomial growth within a broader sharp-bound question. I checked that formulation, their [separation into two reduction tasks](https://arxiv.org/pdf/1605.03613v3#page=11), [Seysen's abstract](https://link.springer.com/article/10.1007/BF01202355), and [Maze, Proposition 2.2](https://arxiv.org/pdf/0911.5049v3#page=3) on the alternative sum-of-squares measure. None supplies the polynomial estimate used here.

## 4. Prior-work and algorithm screen

**No earlier matching uniform exponent located in the targeted search of 14 December 2026.** Searches included “polynomial Seysen bound”, “Seysen condition number”, “Seysen measure”, “simultaneous reduction”, “polynomially conditioned”, “Gram–Schmidt decay”, “integer shears”, “reverse Minkowski”, “lattice distortion”, “16” and “algorithm” in combinations. I checked recent web and arXiv-indexed results, indexed AI and public-repository results, GitHub commit searches including the comparison repository, and targeted MathOverflow, Math Stack Exchange and zbMATH queries. Zenodo returned no results for “Seysen” with “lattice”, for “polynomial Seysen bound” on retry, or for “simultaneous reduction” with “dual” and “lattice”. The separate source-ID query and arXiv date-sort endpoint timed out. This is not a guarantee of priority.

The algorithmic comparison is distinct. The [lattice-distortion algorithms in BDS, Theorem 1.4](https://arxiv.org/pdf/1605.03613v3#page=4) concern an approximation and time tradeoff. [Bennett, Theorem 1.5](https://home.cs.colorado.edu/~hbennett/publications/bases.pdf#page=4) concerns approximating the optimal Seysen condition number of a particular input; the indexed theorem excerpt was available, but the direct PDF request returned 503 on this pass. A relative approximation is not an absolute worst-case estimate. The [separate algorithmic draft](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/427ad6c2eb2c544fc1dd1e6f3753d80aa2b0f319/research/seysen-unitriangular/ALGORITHM.md) states a bound with exponent $`1441`$ on rational inputs. Its algorithm and running time were **not** reviewed here. The smaller-peel theorem does not establish the new exponent for that algorithm, nor does it give a polynomial-time construction.

## 5. Reproducibility and disposition

No computation is needed. I reran the existing [exact rational shear checker](../../results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/checks/REPLAY.md) with Python 3.12.16 and SymPy 1.14.0, using the documented command from the proof directory. It exited successfully on 135 inputs in about seven seconds. This is **sanity-only** and does not test the Gaussian argument.

No mathematical repair or unresolved gap was identified. The release text integrates the intermediate central calculation and makes the uniformity, stopping bounds and two mass ranges explicit. The original theorem, its report and its badge are unchanged. This is a stronger bound for the same ranked result.
