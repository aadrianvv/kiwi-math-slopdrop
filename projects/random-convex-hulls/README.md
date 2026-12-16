# P19. Random convex hulls: variance and asymptotic expansions

[Overview](../../README.md) | [Ranking](../../RANKING.md) | [Projects](../../projects/README.md) | [Fields](../../README.md#results-by-field)

**Project rank 3** — 5 chapters.

Wet-part bounds hold for every body. Fixed polytopes admit logarithmic expansions. Affine-area limits describe the joint covariance on the power scale, and face-count differences have equivalents in two classes.

[Supporting notes, data and checks](../../integration/FILES.md#p19)

A ✓ in **Rev.** opens the novelty assessment. **Status** shows proof method and Lean coverage. [Status key](../../README.md#reading-the-tables)

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 1. Signature results** (3) | | | |
| **6.** | [The Bárány–Reitzner wet-part variance conjecture in all dimensions](../../results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) | R191 | ✅ | [✓](../../review/reports/r191.md#5-prior-work) |
| **30.** | [Joint Gaussian approximation for random hulls, including unbounded log-concave laws](../../projects/random-convex-hulls/r551-random-hull-mixed-gaussian/LOG-CONCAVE.md) | R551 | ⬜ | [✓](../../review/reports/r551.md#5-prior-work) |
| **33.** | [Sharp fastest intrinsic-volume approximation by random hulls](../../projects/random-convex-hulls/r550-random-hull-intrinsic-deficit/SECOND-LOG.md) | R550 | ⬜ | [✓](../../review/reports/r550.md#5-prior-work) |
| | **Tier 3. Distinguished results** (1) | | | |
| **166.** | [Random hulls in fixed polytopes: flag-additive variances and full logarithmic expansions](../../results/discrete-geometry-and-tilings/r215-random-polytope-flag-expansions/PROOF.md) | R215 | ⬜ | [✓](../../review/reports/r215.md#5-prior-work) |
| | **Tier 4. Flagships** (1) | | | |
| **256.** | [Affine-surface-area covariance and higher differences of expected face counts](../../results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/PROOF.md) | R285 | ⬜ | [✓](../../review/reports/r285.md#5-prior-work) |

---

<!-- original project guide -->

How much does the convex hull of a uniform sample fluctuate? The
wet part controls variance for arbitrary convex bodies. For a fixed
polytope one gets leading coefficients and a full logarithmic expansion.
For every fixed body the covariance also has an affine-area limit on
the power scale, with a zero limit when the affine surface area vanishes.

| Result | Scope |
| --- | --- |
| [R191: the Bárány–Reitzner wet-part variance conjecture](../../results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) | Two-sided variance orders for volume and each face count of uniform random hulls in any fixed-dimensional, volume-one convex body. |
| [R215: flag-additive variances and logarithmic expansions](../../results/discrete-geometry-and-tilings/r215-random-polytope-flag-expansions/PROOF.md) | In a fixed polytope, explicit leading covariance coefficients and full logarithmic expansions, including nonsimple polytopes and both Poisson and fixed-size sampling. It does not assert uniformity under degeneration of the polytope. |
| [R285: affine-area covariance and higher differences](../../results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/PROOF.md) | For each fixed convex body the joint covariance has a limit after power normalization. In the fixed-size model, fixed-order differences of expected face counts have leading equivalents for positive affine area or polytopes. |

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

The notation $\Gamma_d$ in R285 refers to a different matrix: it
occurs at the power scale and is multiplied by affine surface area.
For a polytope that area is zero. The logarithmic scale of R215
therefore gives information not supplied by this vanishing limit.
No eventual monotonicity statement is made here for other zero-area
bodies.
