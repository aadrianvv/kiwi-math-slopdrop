# P19. Random convex hulls: variance and asymptotic expansions

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 3** — 2 chapters.

Wet-part bounds give the order of the variances for every convex body. For a fixed polytope, the expansion identifies their leading constants and lower logarithmic terms.

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 1. Signature results** (1) | | | |
| **4.** | [The Bárány–Reitzner wet-part variance conjecture in all dimensions](../../results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) | R191 | ⬜ | [✓](../../review/reports/r191.md#5-prior-work) |
| | **Tier 3. Distinguished results** (1) | | | |
| **55.** | [Random hulls in fixed polytopes: flag-additive variances and full logarithmic expansions](../../results/discrete-geometry-and-tilings/r215-random-polytope-flag-expansions/PROOF.md) | R215 | ⬜ | [✓](../../review/reports/r215.md#5-prior-work) |

---

<!-- original project guide -->

How much does the convex hull of a uniform sample fluctuate? These two
theorems answer at different levels of generality: arbitrary convex
bodies admit bounds in terms of the wet part, and fixed polytopes admit
leading coefficients and a full logarithmic expansion.

| Result | Scope |
| --- | --- |
| [R191: the Bárány–Reitzner wet-part variance conjecture](../../results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) | Two-sided variance orders for volume and each face count of uniform random hulls in any fixed-dimensional, volume-one convex body. |
| [R215: flag-additive variances and logarithmic expansions](../../results/discrete-geometry-and-tilings/r215-random-polytope-flag-expansions/PROOF.md) | In a fixed polytope, explicit leading covariance coefficients and full logarithmic expansions, including nonsimple polytopes and both Poisson and fixed-size sampling. It does not assert uniformity under degeneration of the polytope. |

In dimension $d$, put $a_d=1/((d+1)^{d-1}(d-1)!)$. The known
wet-part asymptotic for a fixed unit-volume polytope $K$ is
$W_K(t)\sim a_d\operatorname{flag}(K)t(\log(1/t))^{d-1}$
([Bárány–Reitzner, (1.1)](https://users.renyi.hu/~barany/cikkek/var-aim.pdf#page=2),
crediting Affentranger–Wieacker and Bárány–Buchta).
Combining it with R215 shows that the normalized variances in R191
converge in this setting: the ratios to $W_K(1/n)/n$ for volume and to
$nW_K(1/n)$ for the $i$-face count tend respectively to
$\Gamma_d(0,0)/a_d$ and $\Gamma_d(i+1,i+1)/a_d$, where $\Gamma_d$ is
the matrix defined in R215. The flag count cancels. This comparison is
a corollary linking the two entries, not an additional ranked result.
