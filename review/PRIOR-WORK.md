# Prior work and changes in scope

Snapshot of 12 December 2026. We checked for work available before the session, including papers, preprints, public proof repositories and archived drafts. We also count relevant work located during the session. A prior public claim warrants disclosure even when its proof has not been independently checked here. Search coverage varies by topic. Recent repositories and preprints can be missing from indexes, and some API searches were rate-limited.

The [placement table](../RANKING.md) counts proposed contributions. We have no formal verification of these drafts and no external peer review. Independent reads within this session were by AI agents. Matching finite computations support only the stated finite steps.

Earlier placements in this log are historical estimates. See the [current ranks](../RANKING.md).

## Originally ranked claims

In the first 49 proposals considered for placement, 18 were estimated in the flagship band. Two proposals were withdrawn. A third moved from flagship to major. This leaves 47 of those entries, including 15 of their original flagship candidates. The total includes narrowed claims. These fractions describe the audit history and cannot estimate the probability that a remaining result is novel.

| Earlier estimate | Revised treatment | Reason |
|---|---|---|
| #2 grid bound | Unranked | [Hara](https://github.com/renomu/No-Four-on-a-Circle-Problem-in-the-Grid/blob/2181ef8a1fd85602f7910ef985945ee0d103ab62/JCTA_Supplementary_Code/README.md) and [Guo](https://github.com/VictorZhenyuGuo/The-No-Four-On-A-Circle-Problem/blob/dd5eb7052b864c34cb562bb41c694db080358fc0/LiteralMainTheorems.lean#L70-L72) report the stronger limiting coefficient 5/2. |
| #3 ordinary derivative discriminants | Unranked | [November 27 proof](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/riener-2605.25743-conjHermite/PROOF.md) covers both conjectures. The [directional result](../self-posed/r129-directional-hermite-matrices/PROOF.md) is a separate extension. |
| #2 binary extension complexity | [#14](../partials/r140-binary-extension-complexity/PROOF.md) | [Lee](https://doi.org/10.5281/zenodo.24687463) already reports non-additivity for 0/1 polytopes. Our example reduces the dimension from 1,104,336 to 31. |
| #25 affine flats | [#49](../partials/r178-avoiding-flats-in-grids/PROOF.md) | [Yu](https://doi.org/10.5281/zenodo.24805449) gives a stronger Green 74 construction at dimension 7 and from 9 upward. The remaining comparison concerns dimensions 5, 6 and 8, along with general flat parameters. |
| #46 three-point fairness | [#75](../partials/r184-letac-three-points/PROOF.md) | [Kenjaev](https://doi.org/10.5281/zenodo.23311094) covers the entire reduced gap three case. We retain gap four. |
| #53 progression and outlier | [#62](../partials/r183-letac-an-isolated-point/PROOF.md) | [Yu](https://doi.org/10.5281/zenodo.24803286) covers an outlier divisible by the step. The new range requires a sufficiently distant outlier off that lattice. |
| #96 double fundamental bijection | [#113](../partials/r188-double-fundamental-bijection/PROOF.md) | [He](https://doi.org/10.5281/zenodo.25033302) gives a general recurrence. We retain the bounds on the count and bit complexity of the second iterate. |

## Other material qualifications

* [Ehrhart functions](../self-posed/r001-ehrhart-coefficient-fluctuations/PROOF.md) concern simultaneous fluctuations up to a common scale with exact indices. The minimal-index period case already appears implicit in [He](https://doi.org/10.5281/zenodo.25038504).
* [Neighbourly codes](../results/discrete-geometry-and-tilings/r105-neighbourly-codes/PROOF.md) propose an extension from weight nine for size and eight for uniqueness. The draft identifies the contributions of GKP and [Eriksson](https://doi.org/10.5281/zenodo.24731706).
* [Cyclic pattern avoidance](../results/enumerative-combinatorics/r117-cyclic-pattern-avoidance/PROOF.md) concerns asymptotics. [He](https://doi.org/10.5281/zenodo.25034262) gives a separate exact fixed-size formula. Likewise the [Cayley packing estimate](../results/graphs-and-algorithms/r101-cayley-tree-packings/Cayley-packing.md) concerns growing list sizes alongside earlier exact coefficient formulas.
* [Gibbs walks](../results/number-theory-and-additive/r048-gibbs-walks-and-irrational-translates/PROOF.md) use the inverse digit-pair walk from the [comparison repository](https://github.com/1337isnot1337/solved-conjectures/tree/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea/results/simmons-weiss-hausdorff). The proposed joint genericity result requires stronger assumptions on the law.
* [The sandpile window](../projects/random-sandpiles-and-smith-laws/p8a-connectivity-window.md) uses the Fourier framework of [Jung, Lee and Yu](https://arxiv.org/abs/2603.12879). The proposed extension retains exceptional labels in the additive connectivity window and permits deterministic missing edges.
* [The Alzer–Berg draft](../self-posed/r166-alzer-berg-boundary/PROOF.md) addresses strict concavity and a sharp slope. Its opening paragraph credits earlier contact and boundary results. Its interval computation is required for strict concavity.

## Later checks on the older targets

These are scope changes or credits within entries. They do not add another withdrawal to the two in the original table.

| Topic | What predates or overlaps the draft | Scope retained for review |
|---|---|---|
| [Ford’s divisor intervals](../projects/divisors-in-intervals/supporting/ford/PRIORITY.md) | The bounds in Nicolae’s review of de la Bretèche (2008) already imply failure of polynomial dependence at ten divisors. Combined with Ford, they give the order for each fixed $x=z^a$ with $a>\max(2,r-1)$. The full chapter was unavailable. | Dependence on $x$ itself at eleven divisors, the transition near the square, and the [complementary range](../projects/divisors-in-intervals/supporting/ford/complement-prior.md) under its stated restrictions. |
| [Gaussian and iid Kac polynomials](../self-posed/r031-finite-gaussian-kac-polynomials/PRIOR.md) | The infinite series gap constant was known. Matuzas also treats stationary crossings near dimension two. His finite zero-count estimates allow a factor $n^{o(1)}$. | A positive finite limit after normalization for finite polynomials, subject to the hypotheses in the [Gaussian](../self-posed/r031-finite-gaussian-kac-polynomials/PROOF.md) and [iid](../self-posed/r033-real-root-avoidance-with-iid-coefficients/PROOF.md) drafts. |
| [Cross-agreement](../partials/r061-pach-tardos-cross-intersecting-vectors/mixed/PRIOR.md) | Matsumoto and Tokushige (1989) give the binary optimum. No separate placement for the binary calculation. | The large-alphabet theorem, boundary criterion and two mixed-alphabet regimes. |
| [Cayley trees](../results/graphs-and-algorithms/r101-cayley-tree-packings/cayley/ADDENDUM.md) | Exact counting formulas already exist. | Growing-list asymptotics, including the correction to the logarithm at maximum packing. |
| [Brownian survival](../projects/fractional-brownian-persistence-and-conditioning/supporting/fractional/PRIOR.md) | Mönch already gives the one-sided equivalent below $H=1/2$. | The smoother range and the power error, subject to the hypotheses of the draft. |
| [Orthant occupation](../projects/brownian-ranks-and-first-passage/supporting/ranks/PRIOR.md) | Nakayama's fixed-dimensional scope remains unresolved. | The large-dimensional uniform profile. |
| [Booksize](../projects/extremal-booksize/supporting/patterns/diagonal.md) | The marked matching extraction follows also from a stronger fractional coloring theorem. The proof here is elementary. | Reciprocal-integer limits, a finite entropy lower bound and their transition consequences. |

These comparisons concern individual statements. A search without a match does not establish priority, and proof review remains separate.

## Partial results retained

The [index](../RANKING.md) describes the scope of each draft. In particular the sharp constant for Eulerian orientations, the limiting density in [Wiesner’s problem](../partials/r185-pair-labelled-graphs/PROOF.md), the exact minimum for [subsequence covers](../partials/r187-subsequence-covers-by-words/PROOF.md), the exponent in [Green 74](../partials/r178-avoiding-flats-in-grids/PROOF.md), and the exact extremizers in [carousel inducibility](../partials/r127-carousel-tournaments/PROOF.md) remain unsettled by these drafts. The Wiesner proof gives a three-class counterexample to one attempted intermediate inequality. It does not refute the candidate sharp bound.
