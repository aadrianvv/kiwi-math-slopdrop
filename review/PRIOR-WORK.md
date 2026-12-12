# Prior work and changes in scope

Snapshot of 12 December 2026. We checked for work available before the session, including papers, preprints, public proof repositories and archived drafts. We also count relevant work located during the session. A prior public claim warrants disclosure even when its proof has not been independently checked here. Search coverage varies by topic. Recent repositories and preprints can be missing from indexes, and some API searches were rate-limited.

The [placement table](../RANKING.md) counts proposed contributions. We have no formal verification of these drafts and no external peer review. Independent reads within this session were by AI agents. Matching finite computations support only the stated finite steps.

Earlier placements in this log are historical estimates. See the [current ranks](../RANKING.md).

## Leading results and related work

The initial literature check covered the previous top 20 and 20 related results. A follow-up compared P9a and P11a for the open place. These 42 notes use the revised ranks. They address scope and credit. The [ledger](LEDGER.md) tracks proof reviews separately. The search did not repeat the [full Zenodo comparison](ZENODO-OVERLAPS.md) for the 188 additions. Some comparisons used abstracts or later accounts. Absence of a match does not establish priority.

### First 20 entries

| Rank | Proof | Earlier work and scope of the proposal |
|---:|---|---|
| 1 | [P5a](../projects/monotone-subsequences-of-walks/p5a-centered-walks.md) | [Angel, Balka and Peres, Q5.1](https://arxiv.org/abs/1407.2860) bound simple walks from below. The proposed log powers $3/2$ and $3/4$ differ from [numerical fits](../projects/monotone-subsequences-of-walks/supporting/walks/one-sources.md) in both directions. |
| 2 | [R007](../results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/PROOF.md) | [Melczer, Michelen and Mukherjee, Problems 15–16](https://arxiv.org/abs/2003.12872) ask for rates. The draft proposes equivalents with positive constants for the fixed-sum model. |
| 3 | [R011](../results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/PROOF.md) | [Earlier ranges](../results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/PRIOR.md) include small and sufficiently large intersections. [W36.3](reports/wave-36-3.md) supplies a reviewed special case. The intermediate range, small ground sets and equality classification require separate checks. |
| 4 | [R033](../self-posed/r033-real-root-avoidance-with-iid-coefficients/PROOF.md) | [Earlier exponents](https://arxiv.org/abs/2410.20714) allow subpolynomial factors. The claim is a positive prefactor for finite even-degree polynomials, including discrete coefficient laws. |
| 4 | [R052](../results/discrete-geometry-and-tilings/r052-large-holes-in-even-dimensions/PROOF.md) | Valtr’s 2002 conjecture concerns sets in general position. The plane and odd dimensions were known. The draft addresses even dimensions starting at four. |
| 6 | [P5d](../projects/monotone-subsequences-of-walks/p5d-fixed-covariance.md) | [Question 5.2](https://arxiv.org/abs/1407.2860) and [Question 1.8](https://arxiv.org/abs/1504.04789) concern walks and Brownian restrictions. The proposed exponent links them for fixed nonsingular covariance. |
| 7 | [P6a](../projects/linear-extensions-and-order-polytopes/p6a-extremal-rates.md) | [McDiarmid, Penman and Iliopoulos](https://arxiv.org/abs/1603.02901) give bounds at fixed density. The proposal identifies both extremal exponential rates for interior densities. |
| 8 | [P16a](../projects/prime-supports-and-deletion-thresholds/p16a-prime-supports.md) | Erdős asked for estimates. The draft gives a polynomial exponent. [Possible overlap](../projects/prime-supports-and-deletion-thresholds/supporting/support/PRIORITY.md#possible-overlap-on-small-excess) affects small excess and transition estimates. A general equivalent remains open. |
| 9 | [P4a](../projects/fractional-brownian-persistence-and-conditioning/p4a-one-sided-survival.md) | [Mönch, Theorem B](https://arxiv.org/abs/2607.21374) gives the equivalent below $1/2$. The draft adds the upper Hurst range and a relative power saving. |
| 10 | [P5e](../projects/monotone-subsequences-of-walks/p5e-planar-restrictions.md) | [Balka and Peres, Theorem 1.2](https://arxiv.org/abs/1406.2789) and [Angel et al., Theorem 1.7 and Corollary 1.4](https://arxiv.org/abs/1504.04789) give the benchmarks. The draft makes both bounds strict in the plane. |
| 11 | [P10a](../projects/brownian-ranks-and-first-passage/p10a-laggard.md) | [Equation (11)](https://arxiv.org/abs/cond-mat/0210501) predicts coefficient one heuristically. The proposed limiting coefficient exceeds 1.42. |
| 12 | [P4b](../projects/fractional-brownian-persistence-and-conditioning/p4b-integrated-persistence.md) | [Molchan’s conditional argument](https://arxiv.org/abs/2509.10265v1) already challenged the formula. The claim is unconditional strict asymmetry and a linear estimate near $1/2$. |
| 13 | [P8a](../projects/random-sandpiles-and-smith-laws/p8a-connectivity-window.md) | [Jung, Lee and Yu](https://arxiv.org/abs/2603.12879) handle the supercritical regime. The extension tracks isolates in the critical window and allows dense deterministic hosts. |
| 14 | [P10c](../projects/brownian-ranks-and-first-passage/p10c-rank-persistence.md) | [Ben-Naim and Krapivsky](https://arxiv.org/abs/1009.0239) give the cone lower bound and numerical evidence of a gap. The targets are the two limits and strictness for origin crossings. |
| 15 | [P7a](../projects/extremal-booksize/p7a-linear-deficit.md) | [Bollobás and Nikiforov, §4](https://arxiv.org/abs/math/0405080) bound the limiting function and [Potechin](https://arxiv.org/abs/1412.1838) gives order estimates. The draft targets the function and sharp constants. |
| 16 | [P15c](../projects/discrepancy-of-digital-and-hybrid-sequences/p15c-discrepancy-lower-bounds.md) | [Larcher, Problem 17](https://arxiv.org/abs/1407.2380) allows a class answer. The draft covers every fixed quality parameter and shift in the linear model. The unrestricted matrix case still loses iterated logarithms. |
| 17 | [R042](../partials/r042-extra-cube-vertices-in-random-spans/PROOF.md) | [Earlier leading terms](../partials/r042-extra-cube-vertices-in-random-spans/PRIOR.md) concern two different events. The extra-vertex expansion stops at codimension two. The rectangular dependence expansion reaches codimension one. |
| 18 | [R031](../self-posed/r031-finite-gaussian-kac-polynomials/PROOF.md) | [Physics predictions and infinite-series constants](../self-posed/r031-finite-gaussian-kac-polynomials/PRIOR.md#earlier-predictions-for-finite-degree) precede the proposed prefactor for finite Gaussian polynomials. |
| 19 | [W3.7](../results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md) | [McAllister and Moriarity](https://arxiv.org/abs/1509.03680) cover polygons. [He](https://doi.org/10.5281/zenodo.25038504) gives the same general theorem by a different construction on the same day. The [existing report](reports/wave-3-7.md) records the release chronology. |
| 20 | [P9a](../projects/quantitative-helly-numbers/p9a-uniform-bound.md) | [Averkov et al., Theorem 4 and Question 2](https://arxiv.org/abs/1602.07839) give the fixed-dimension exponent and ask for uniformity. The absolute constant with the factor $2^d$ is the issue.

### Related results and follow-up

P6c received the original top-20 check. P11a received a targeted comparison with P9a. The other 20 entries received a lighter search.

| Rank | Proof | Earlier work and scope of the proposal |
|---:|---|---|
| 21 | [P11a](../projects/divisors-in-intervals/p11a-eleven-divisors.md) | [Ford, §5](https://arxiv.org/abs/math/0401223) proposes a polynomial order. [Earlier estimates](../projects/divisors-in-intervals/supporting/ford/PRIORITY.md) already obstruct that form. The draft compares two different upper endpoints for the same interval.
| 22 | [R001](../self-posed/r001-ehrhart-coefficient-fluctuations/PROOF.md) | The minimal-index case appears implicit in [He](https://doi.org/10.5281/zenodo.25038504). The extension prescribes simultaneous fluctuations up to scale and exact face indices. |
| 24 | [P8b](../projects/random-sandpiles-and-smith-laws/p8b-smith-laws.md) | [Mészáros, §8](https://arxiv.org/abs/1806.03736) records the individual parity correction at two. The joint law at the hitting time is the proposed extension. |
| 24 | [P6b](../projects/linear-extensions-and-order-polytopes/p6b-relative-asymptotics.md) | The polynomial factors refine P6a. Their proof depends on the fixed-density estimates. |
| 26 | [P6c](../projects/linear-extensions-and-order-polytopes/p6c-fishburn-trotter.md) | [Fishburn’s abstract](https://doi.org/10.1023/A:1006466932096) specifies all maximizers through $2n-3$. The extension concerns linear counts above that boundary. The full paper was unavailable for a pattern-by-pattern comparison. |
| 27 | [P5b](../projects/monotone-subsequences-of-walks/p5b-continuous-increments.md) | The continuous upper bound tests [Mendonça’s prediction](https://arxiv.org/abs/1610.02709) for three laws. P5a already counts the general growth statement. |
| 28 | [P8d](../projects/random-sandpiles-and-smith-laws/p8d-bipartite-groups.md) | [Singhal](https://arxiv.org/abs/2607.10056) treats odd primes. The target is the prime two in [Conjecture 1.3](https://arxiv.org/abs/2607.08607). |
| 28 | [P4e](../projects/fractional-brownian-persistence-and-conditioning/p4e-arcsine-laws.md) | The proposed endpoint estimates concern three fractional Brownian functionals. Compare density equivalents separately from known persistence exponents. |
| 32 | [P10d](../projects/brownian-ranks-and-first-passage/p10d-orthant-hitting.md) | [Humbert and Raschel](https://arxiv.org/abs/2411.17023) give the exponential rate with a polynomial gap. The draft targets a limiting coefficient. |
| 32 | [P4c](../projects/fractional-brownian-persistence-and-conditioning/p4c-meander.md) | [Aurzada, Buck and Kilian](https://arxiv.org/abs/1907.07608) study penalization. The draft’s objection to their Theorem 2.1 requires its own correctness check. |
| 35 | [P5g](../projects/monotone-subsequences-of-walks/p5g-separable-permutations.md) | [Adhikari et al.](https://arxiv.org/abs/2506.19123) discuss adapting the method. Check the claimed common limit for recursive separable permutations at each sign bias. |
| 37 | [P8c](../projects/random-sandpiles-and-smith-laws/p8c-edge-additions.md) | The proposed decorrelation criterion distinguishes bounded from diverging edge gaps. Search coverage for this dynamic question was limited. |
| 40 | [P4d](../projects/fractional-brownian-persistence-and-conditioning/p4d-excursions.md) | The excursion law and two-endpoint wall asymptotic go beyond the one-endpoint prediction of Zoia, Rosso and Majumdar. |
| 43 | [P5f](../projects/monotone-subsequences-of-walks/p5f-ultra-fat-tails.md) | [Pemantle and Peres, §7](https://arxiv.org/abs/1602.02207) ask about existence of the exponent for the ultra-fat-tailed walk. |
| 45 | [P7b](../projects/extremal-booksize/p7b-transitions.md) | Fox and Loh discuss failure of the square-array asymptotic. The draft seeks explicit transition ranges and constants. |
| 47 | [P7c](../projects/extremal-booksize/p7c-entropy.md) | The entropy formula connects booksize to induced matchings. Comparable results may use the language of coded caching or placement delivery arrays. |
| 47 | [P7d](../projects/extremal-booksize/p7d-square-root-law.md) | Check [Chen, Ma and Wang](https://arxiv.org/abs/2605.02652) and [Li, Liu and Ning](https://arxiv.org/abs/2609.20225) against the claimed square-root correction for growing excess. |
| 70 | [P15a](../projects/discrepancy-of-digital-and-hybrid-sequences/p15a-random-digital-nets.md) | The approach follows [Larcher and Pillichshammer](https://arxiv.org/abs/1302.4251). The claim concerns finite random nets and confidence levels. |
| 76 | [P5c](../projects/monotone-subsequences-of-walks/p5c-oscillating-exponents.md) | The oscillation statement uses both endpoint constructions. The literature search for the generic singular case was limited. |
| 84 | [R086](../results/enumerative-combinatorics/r086-positive-kostka-numbers/PROOF.md) | The scale $n^{7/8}$ concerns the conditional logarithm in [Question 17](https://arxiv.org/abs/2003.12872). A limit law remains open. |
| 124 | [R136](../self-posed/r136-weighted-constant-cross-intersections/PROOF.md) | Positive weights extend R011. Check the equality cases separately from the unweighted product bound. |
| 125 | [P16b](../projects/prime-supports-and-deletion-thresholds/p16b-deletion-thresholds.md) | The near-full-density deletion question also appears in the [983 discussion](https://www.erdosproblems.com/983). Its scale differs from P16a’s small-excess case. |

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
