# kiwi-math-slopdrop

> **Research branch** · [Top 50 Lean progress and replay](formalization/checkpoints/dot-integration/README.md) · [Session drafts](research/README.md) · [Dot research archive](research/DOT-RESEARCH.md). The ranking below tracks the reviewed catalog.

[![DOI for all versions](https://zenodo.org/badge/DOI/10.5281/zenodo.25137866.svg)](https://doi.org/10.5281/zenodo.25137866)

AI-assisted proofs, counterexamples and partial results in discrete mathematics, probability, number theory and geometry. Maintained by **Adrián Vázquez Velasco** ([`@aadrianvv`](https://github.com/aadrianvv)).

**[All results by rank](#all-results-by-rank) | [Results by field](#results-by-field) | [Projects](#project-ranking) | [Review status](#review-status) | [Browse full ranking by tier](integration/tiers/README.md) | [Cite](#how-to-cite)**

<!-- generated:notice:begin -->
> [!IMPORTANT]
> **These are proposed proofs.** The ranking assumes the claims hold. A ✓ in **Rev.** links to a literature review assessing novelty, including any known overlap. See **Status** for [Lean verification](formalization/SCOPES.md).
<!-- generated:notice:end -->

## Research highlights

Ten selected results from across the collection, chosen for their mathematical impact, surprising conclusions and breadth rather than by rank alone. ✅ means the ranked theorem has full [Lean 4 coverage](formalization/SCOPES.md); 🟡 means partial Lean coverage. All selections have linked literature assessments; unmarked results are not Lean-formalized, including explicitly identified computer-assisted arguments.

- ✅ **[Seysen's lattice reduction: from quasipolynomial to polynomial](results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/PROOF.md).** Every rank-$n$ Euclidean lattice admits a basis $B=(b_i)$ with dual basis $(b_i^*)$ such that $\max_i\|b_i\|\,\|b_i^*\|\le C_\epsilon n^{16+\epsilon}$ for every fixed $\epsilon>0$. The [sharpened polynomial existence bound](review/notes/r189-small-peels.md) replaces the classical quasipolynomial growth; it neither claims the optimal exponent nor a polynomial-time algorithm.

- ✅ **[Schäffer's girth conjecture (1976): a counterexample](results/discrete-geometry-and-tilings/s0002-schaffer-girth/PROOF.md).** Even a real-analytic, strongly convex norm ball in three dimensions, arbitrarily smoothly close to a Euclidean ball, can have Minkowski girth strictly greater than $2\pi$. Nonellipsoidal examples with girth exactly $2\pi$ also refute the proposed equality characterization. The construction uses exact computer-assisted checks and rules out the conjecture for unrestricted antipodal sphere curves, not just central sections.

- ✅ **[Every well-quasi-order is a countable union of better-quasi-orders](results/posets-and-topology/r190-abk-wqo-decomposition/PROOF.md).** The Abraham–Bonnet–Kubiś decomposition conjecture is answered in ZFC, with no restriction on cardinality. Each piece even admits finitely many ordinal coordinates whose joint comparison implies comparison in the original order.

- ✅ **[Random walks hide two different logarithmic laws](projects/monotone-subsequences-of-walks/p5a-centered-walks.md).** The longest weakly increasing subsequence of a centered finite-variance random walk has sharp expected order $\sqrt n(\log n)^{3/2}$ for lattice laws through zero, but $\sqrt n(\log n)^{3/4}$ for Gaussian increments and, more generally, spread-out laws. Both sharp powers also hold almost surely in logarithmic scale. A universal upper bound with exponent $3/2$ answers the Angel–Balka–Peres question.

- ✅ **[Aldous's meeting-time conjecture (1991)](results/analysis-probability-and-optimization/s0001-aldous-nonreversible-meeting/PROOF.md).** For every irreducible continuous-time Markov chain on $n$ states, let $M$ be the worst expected meeting time of two independent copies and $H$ the worst expected hitting time of one copy. The Lean-verified bound $M\le40(n-1)H$ has the optimal order in $n$, as Aldous's directed-cycle example shows. No reversibility hypothesis is needed.

- ✅ **[Gorenstein Hilbert functions in codimension four are unimodal](results/algebra-and-coding/r402-codimension-four-unimodality/PROOF.md).** Every standard graded Artinian Gorenstein algebra over a characteristic-zero field with embedding dimension at most four has a Hilbert vector that is nondecreasing up to its middle and nonincreasing thereafter. There is no restriction on initial or socle degree; the stronger SI and Lefschetz properties are separate questions. [Lean theorem and scope](formalization/R402-SCOPE.md).

- ✅ **[Ellipses maximize the probability of random points being in convex position](results/discrete-geometry-and-tilings/s0004-ellipse-convex-position/PROOF.md).** Choose $n$ independent uniform points from any planar convex body of positive area. The chance that every point is a vertex of their convex hull is maximized precisely by ellipses, for every $n\ge4$. The new argument resolves the upper-extremizer side for every $n\ge6$ (the cases four and five were known); it does not claim the conjectured triangle minimum.

- ✅ **[Erdős #786: the exact density of sets with equal-length subset products](results/number-theory-and-additive/r199-erdos-786-finite-product-density/PROOF.md).** If equal products of distinct elements must use equally many factors, the largest subset of $[N]$ has asymptotic size $(0.828499506\ldots+o(1))N$. The same sharp constant holds even under the weaker requirement of equal parity of the number of factors, and near-extremizers differ from the known prime-factor construction by only $o(N)$ integers.

- 🟡 **[An optimal alphabet for synchronization strings](results/algebra-and-coding/r209-synchronization-string-alphabet/PROOF.md).** A deterministic construction attains the optimal alphabet-size order $\Theta(\epsilon^{-3/2})$ for arbitrarily long strings that enable synchronization despite insertions and deletions, matching the known lower bound. Partial Lean verification covers finite matching-density existence, not the full construction.

- **[The Erdős–Lovász maximum for four-element sets is exactly 42](results/posets-and-topology/s1277-frankl-four/PROOF.md).** How many distinct four-element sets can meet pairwise while no three points hit them all? The exact answer is $42$, with [exactly two maximizing families up to relabeling](results/posets-and-topology/s1277-frankl-four/frankl-four-equality.md). Both examples were known; the new classification proves exhaustiveness. This settles the 1996 fixed-order question using an exact computer-assisted finite reduction and reproducible integer-arithmetic certificates.

---

## Release Overview

**2370 ranked contributions** comprise **2190 standalone entries** and **180 chapters** in **45 projects**.

<!-- generated:overview:begin -->
<table>
<thead>
<tr><th rowspan="2" align="left">Collection</th><th colspan="3">Catalog entries</th><th rowspan="2">Ranked</th></tr>
<tr><th>Original<br>by GPT-6.2</th><th>Added<br>by Astra 6.3</th><th>Total</th></tr>
</thead>
<tbody>
<tr><td><a href="#project-ranking"><b>Deep multi-theorem projects</b></a></td><td align="right">3</td><td align="right">42</td><td align="right"><b>45</b></td><td align="right">180</td></tr>
<tr><td><a href="results/README.md"><b>Results on externally posed problems</b></a></td><td align="right">151</td><td align="right">1827</td><td align="right"><b>1978</b></td><td align="right">1978</td></tr>
<tr><td><a href="bijections-and-methods/README.md"><b>Requested proofs, bijections and algorithms</b></a></td><td align="right">16</td><td align="right">1</td><td align="right"><b>17</b></td><td align="right">17</td></tr>
<tr><td><a href="partials/README.md"><b>Partial theorems</b></a></td><td align="right">40</td><td align="right">69</td><td align="right"><b>109</b></td><td align="right">109</td></tr>
<tr><td><a href="self-posed/README.md"><b>Self-posed follow-ups</b></a></td><td align="right">31</td><td align="right">55</td><td align="right"><b>86</b></td><td align="right">86</td></tr>
<tr><td><a href="#all-results-by-rank"><b>Total</b></a></td><td align="right">241</td><td align="right">1994</td><td align="right"><b>2235</b></td><td align="right">2370</td></tr>
</tbody>
</table>
<!-- generated:overview:end -->

**Lean status by rank tier.** Select a tier to jump to its results. The first three tiers distinguish the leading contributions above the original flagship threshold. The ⬜ column includes all three statuses without Lean coverage.

<!-- generated:rank-bands:begin -->
<table>
<thead>
<tr><th rowspan="2" align="left">Rank tier</th><th rowspan="2">Entries</th><th colspan="4">Lean status</th></tr>
<tr><th>⬜</th><th>🟡</th><th>🟢</th><th>✅</th></tr>
</thead>
<tbody>
<tr><td><a href="#t1-signature-results">1.&nbsp;Signature&nbsp;results</a></td><td align="right"><b>51</b></td><td align="right">20</td><td align="right">0</td><td align="right">0</td><td align="right">31</td></tr>
<tr><td><a href="#t2-landmark-results">2.&nbsp;Landmark&nbsp;results</a></td><td align="right"><b>126</b></td><td align="right">120</td><td align="right">1</td><td align="right">0</td><td align="right">5</td></tr>
<tr><td><a href="#t3-distinguished-results">3.&nbsp;Distinguished&nbsp;results</a></td><td align="right"><b>672</b></td><td align="right">665</td><td align="right">1</td><td align="right">0</td><td align="right">6</td></tr>
<tr><td><a href="#t4-flagships">4.&nbsp;Flagships</a></td><td align="right"><b>697</b></td><td align="right">689</td><td align="right">1</td><td align="right">0</td><td align="right">7</td></tr>
<tr><td><a href="#t5-major-advances">5.&nbsp;Major&nbsp;advances</a></td><td align="right"><b>267</b></td><td align="right">248</td><td align="right">3</td><td align="right">0</td><td align="right">16</td></tr>
<tr><td><a href="#t6-strong-general-results">6.&nbsp;Strong&nbsp;general&nbsp;results</a></td><td align="right"><b>215</b></td><td align="right">195</td><td align="right">2</td><td align="right">2</td><td align="right">16</td></tr>
<tr><td><a href="#t7-strong-scoped-advances">7.&nbsp;Strong&nbsp;scoped&nbsp;advances</a></td><td align="right"><b>91</b></td><td align="right">82</td><td align="right">6</td><td align="right">1</td><td align="right">2</td></tr>
<tr><td><a href="#t8-strong-specialized-results">8.&nbsp;Strong&nbsp;specialized&nbsp;results</a></td><td align="right"><b>63</b></td><td align="right">62</td><td align="right">0</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="#t9-substantial-contributions">9.&nbsp;Substantial&nbsp;contributions</a></td><td align="right"><b>70</b></td><td align="right">65</td><td align="right">2</td><td align="right">1</td><td align="right">2</td></tr>
<tr><td><a href="#t10-solid-scoped-contributions">10.&nbsp;Solid&nbsp;scoped&nbsp;contributions</a></td><td align="right"><b>25</b></td><td align="right">20</td><td align="right">4</td><td align="right">1</td><td align="right">0</td></tr>
<tr><td><a href="#t11-specialized-completions-and-partials">11.&nbsp;Specialized&nbsp;completions&nbsp;and&nbsp;partials</a></td><td align="right"><b>31</b></td><td align="right">28</td><td align="right">2</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="#t12-focused-refinements">12.&nbsp;Focused&nbsp;refinements</a></td><td align="right"><b>28</b></td><td align="right">27</td><td align="right">1</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><a href="#t13-narrow-exact-results">13.&nbsp;Narrow&nbsp;exact&nbsp;results</a></td><td align="right"><b>16</b></td><td align="right">16</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><a href="#t14-companions-and-limited-advances">14.&nbsp;Companions&nbsp;and&nbsp;limited&nbsp;advances</a></td><td align="right"><b>18</b></td><td align="right">18</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><b>Total</b></td><td align="right"><b>2370</b></td><td align="right">2255</td><td align="right">23</td><td align="right">5</td><td align="right">87</td></tr>
</tbody>
</table>
<!-- generated:rank-bands:end -->

### Reading the tables

**Status** shows the proof method and the extent of [Lean verification](formalization/SCOPES.md) for the ranked claim.

- ⬜ Written proof without bundled checks — ⚙️ Written proof with supplementary checks — 🖥️ A proof step relies on computation or a certificate
- 🟡 Partial Lean 4 — 🟢 Partial Lean 4 with computer checks completing the argument — ✅ Full Lean 4 coverage

A ✓ in **Rev.** opens the literature assessment for that result. A dash means no assessment is linked. [Original computation roles](review/computation-roles.tsv) | [Additional computation roles](integration/computation-roles.tsv)

**IDs** follow the original codes for waves (W3.7), audits (A.C3) and project chapters (P5a). Standalone contributions use R and S codes, with S identifying the December 16 research campaign. Tied results share a rank, as in 1, 2, 2, 4. [Browse by tier](integration/tiers/README.md) | [Full ranking and scope notes (bulk Markdown)](RANKING.md) | [Full data](integration/ranking.tsv)

---

### All results by rank

<!-- generated:ranking:begin -->
Showing ranks 1–50; [complete detailed ranking](RANKING.md).

| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | **Tier 1. Signature results** (50) | | | |
| **1.** | [Polynomial simultaneous reduction of a lattice and its dual](results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/PROOF.md) | R189 | ✅ | [✓](review/reports/r189.md#5-prior-work) |
| **2.** | [The Abraham–Bonnet–Kubiś conjecture: every WQO is σ-BQO](results/posets-and-topology/r190-abk-wqo-decomposition/PROOF.md) | R190 | ✅ | [✓](review/reports/r190.md#5-prior-work) |
| **3.** | [Sharp log powers for increasing subsequences in centered walks](projects/monotone-subsequences-of-walks/p5a-centered-walks.md) | P5a | ✅ | [✓](review/reports/r009.md#5-prior-work) |
| **4.** | [Exact projections of Gorenstein Hilbert vectors](results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) | R401 | ✅ | [✓](review/reports/r401.md#5-prior-work) |
| **4.** | [Gorenstein Hilbert functions in codimension four are unimodal](results/algebra-and-coding/r402-codimension-four-unimodality/PROOF.md) | R402 | ✅ | [✓](review/reports/r402.md#5-prior-work) |
| **6.** | [The Bárány–Reitzner wet-part variance conjecture in all dimensions](results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) | R191 | ✅ | [✓](review/reports/r191.md#5-prior-work) |
| **7.** | [Stauffer’s exact near-critical cluster-size profile](results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/PROOF.md) | R404 | ⬜ | [✓](review/reports/r404.md#5-prior-work) |
| **8.** | [Aldous’s nonreversible meeting-time conjecture](results/analysis-probability-and-optimization/s0001-aldous-nonreversible-meeting/PROOF.md) | S0001 | ✅ | [✓](review/reports/s0001.md#5-prior-work) |
| **9.** | [Minimum volume product for real subspaces of Lᵖ, 1 < p < 2](results/discrete-geometry-and-tilings/r192-lp-subspaces-volume-product/PROOF.md) | R192 | ✅ | [✓](review/reports/r192.md#5-prior-work) |
| **10.** | [Schäffer’s unrestricted girth conjecture](results/discrete-geometry-and-tilings/s0002-schaffer-girth/PROOF.md) | S0002 | ✅ | [✓](review/reports/s0002.md#5-prior-work) |
| **11.** | [Exponential Riesz bases on convex domains](results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/PROOF.md) | R403 | ✅ | [✓](review/reports/r403.md#5-prior-work) |
| **12.** | [Asymptotics for graphical partitions and dominance probabilities](results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/PROOF.md) | R007 | ⚙️ | [✓](review/reports/r007.md#5-prior-work) |
| **13.** | [Translinearity implies bounded merge-width](results/graphs-and-algorithms/r399-translinear-merge-width/PROOF.md) | R399 | ✅ | [✓](review/reports/r399.md#5-prior-work) |
| **14.** | [Sharp order for discrete slicing in every codimension](results/discrete-geometry-and-tilings/r193-sharp-discrete-slicing/PROOF.md) | R193 | ✅ | [✓](review/reports/r193.md#5-prior-work) |
| **15.** | [Dembo’s Brownian continuum cover-time law](results/analysis-probability-and-optimization/s0003-dembo-brownian-cover/PROOF.md) | S0003 | ⬜ | [✓](review/reports/s0003.md#5-prior-work) |
| **16.** | [Triangular one-arm and cluster-diameter asymptotics](results/analysis-probability-and-optimization/r398-triangular-one-arm/PROOF.md) | R398 | ✅ | [✓](review/reports/r398.md#5-prior-work) |
| **16.** | [Goldberg’s exact holomorphic constant and extremizers](results/analysis-probability-and-optimization/r400-goldberg-holomorphic-constant/PROOF.md) | R400 | ✅ | [✓](review/reports/r400.md#5-prior-work) |
| **18.** | [Kahn’s fixed-size conjecture at every divisible order](results/graphs-and-algorithms/r549-kahn-fixed-size-independent-sets/PROOF.md) | R549 | ✅ | [✓](review/reports/r549.md#5-prior-work) |
| **19.** | [Equal products of distinct factors: sharp finite density and stability](results/number-theory-and-additive/r199-erdos-786-finite-product-density/PROOF.md) | R199 | ✅ | [✓](review/reports/r199.md#5-prior-work) |
| **20.** | [Polylogarithmic approximation for embeddings into fixed graph topologies](results/graphs-and-algorithms/r412-fixed-host-metric-embedding/PROOF.md) | R412 | ✅ | [✓](review/reports/r412.md#5-prior-work) |
| **21.** | [The Ahlswede–Cai–Zhang constant union conjecture and equality cases](results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/PROOF.md) | R011 | ✅ | [✓](review/reports/r011.md#5-prior-work) |
| **22.** | [Ellipse maximizes planar convex-position probability for every sample size](results/discrete-geometry-and-tilings/s0004-ellipse-convex-position/PROOF.md) | S0004 | ✅ | [✓](review/reports/s0004.md#5-prior-work) |
| **23.** | [A leading constant for real-root avoidance in iid Kac polynomials](self-posed/r033-real-root-avoidance-with-iid-coefficients/PROOF.md) | R033 | ⬜ | [✓](review/reports/r033.md#5-prior-work) |
| **23.** | [Valtr’s large-hole conjecture in even dimensions](results/discrete-geometry-and-tilings/r052-large-holes-in-even-dimensions/PROOF.md) | R052 | ✅ | [✓](review/reports/r052.md#5-prior-work) |
| **25.** | [Planar Brownian recovery from angular occupation](results/analysis-probability-and-optimization/s0005-brownian-angular-recovery/PROOF.md) | S0005 | ⬜ | [✓](review/reports/s0005.md#5-prior-work) |
| **26.** | [A universal subsequence exponent for walks with fixed covariance](projects/monotone-subsequences-of-walks/p5d-fixed-covariance.md) | P5d | ✅ | [✓](review/reports/r006.md#5-prior-work) |
| **27.** | [Rademacher–Vempala random-section convexity conjecture](results/discrete-geometry-and-tilings/s0006-rademacher-vempala-sections/PROOF.md) | S0006 | ✅ | [✓](review/reports/s0006.md#5-prior-work) |
| **28.** | [Monadic NIP and exponential orbit growth](projects/monadic-nip-orbits/EXPONENTIAL.md) | P25a | ⬜ | [✓](review/reports/r407.md#5-prior-work) |
| **29.** | [Analytic Jordan curves preserved by rational maps](results/analysis-probability-and-optimization/r405-analytic-invariant-jordan-curves/PROOF.md) | R405 | ⬜ | [✓](review/reports/r405.md#5-prior-work) |
| **30.** | [An absolute order cutoff for the Upper Matching Conjecture](results/graphs-and-algorithms/r552-upper-matching-catalan-range/ABSOLUTE.md) | R552 | ✅ | [✓](review/reports/r552.md#5-prior-work) |
| **31.** | [Breen et al. Kemeny question: eventual exact barbell maximizer](results/graphs-and-algorithms/s0007-kemeny-eventual-barbell/PROOF.md) | S0007 | ✅ | [✓](review/reports/s0007.md#5-prior-work) |
| **32.** | [Sharp rates for linear extension counts at every comparability density](projects/linear-extensions-and-order-polytopes/p6a-extremal-rates.md) | P6a | ✅ | [✓](review/reports/r012.md#5-prior-work) |
| **33.** | [Bessenrodt–Bowman split Kronecker squares](results/algebra-and-coding/s0047-bessenrodt-bowman-split-kronecker-squares/PROOF.md) | S0047 | 🖥️ | [✓](review/reports/s0047.md#5-prior-work) |
| **34.** | [Higher generic rigidity without large missing faces](projects/rigidity-and-middle-stresses/RIGIDITY.md) | P26a | ✅ | [✓](review/reports/r419.md#5-prior-work) |
| **34.** | [Natural affine reconstruction from middle stresses](projects/rigidity-and-middle-stresses/AFFINE.md) | P26b | ⬜ | [✓](review/reports/r420.md#5-prior-work) |
| **36.** | [Three rays for the zeros and one-points of an entire function](results/analysis-probability-and-optimization/r406-eremenko-three-rays/PROOF.md) | R406 | ⬜ | [✓](review/reports/r406.md#5-prior-work) |
| **37.** | [Growth exponents in Erdős 983(ii) on prime supports](projects/prime-supports-and-deletion-thresholds/p16a-prime-supports.md) | P16a | ✅ | [✓](review/reports/r015.md#5-prior-work) |
| **38.** | [Joint Gaussian approximation for random hulls, including unbounded log-concave laws](projects/random-convex-hulls/r551-random-hull-mixed-gaussian/LOG-CONCAVE.md) | R551 | ⬜ | [✓](review/reports/r551.md#5-prior-work) |
| **39.** | [Boundary-sampled polytope flags and fluctuations](results/discrete-geometry-and-tilings/s0008-boundary-polytope-fluctuations/PROOF.md) | S0008 | ⬜ | [✓](review/reports/s0008.md#5-prior-work) |
| **40.** | [Exceptional percolation local time, full support and Minkowski content](results/analysis-probability-and-optimization/r410-exceptional-percolation-local-time/PROOF.md) | R410 | ⬜ | [✓](review/reports/r410.md#5-prior-work) |
| **41.** | [Karlin’s endpoint conjecture for the finite-interval Landau–Kolmogorov problem](results/analysis-probability-and-optimization/r411-karlin-endpoint/PROOF.md) | R411 | 🖥️ | [✓](review/reports/r411.md#5-prior-work) |
| **42.** | [Shi–Tóth favourite-site integral test and sharp Brownian tail](results/analysis-probability-and-optimization/s0009-shi-toth-favourite-sites/PROOF.md) | S0009 | ⬜ | [✓](review/reports/s0009.md#5-prior-work) |
| **43.** | [Sharp fastest intrinsic-volume approximation by random hulls](projects/random-convex-hulls/r550-random-hull-intrinsic-deficit/SECOND-LOG.md) | R550 | ⬜ | [✓](review/reports/r550.md#5-prior-work) |
| **44.** | [Infinite-time Wiener-sausage intersection](results/analysis-probability-and-optimization/s0010-infinite-wiener-intersection/PROOF.md) | S0010 | ⬜ | [✓](review/reports/s0010.md#5-prior-work) |
| **45.** | [A power-saving asymptotic for one-sided fractional Brownian survival](projects/fractional-brownian-persistence-and-conditioning/p4a-one-sided-survival.md) | P4a | ✅ | [✓](review/reports/r020.md#5-prior-work) |
| **46.** | [Existence of both exponential orbital-growth limits](results/posets-and-topology/r418-cameron-orbital-growth-limits/PROOF.md) | R418 | ✅ | [✓](review/reports/r418.md#5-prior-work) |
| **47.** | [The critical summability spectrum for Eremenko’s deficiencies](results/analysis-probability-and-optimization/r417-eremenko-deficiency-spectrum/PROOF.md) | R417 | ⬜ | [✓](review/reports/r417.md#5-prior-work) |
| **48.** | [Labelled well-quasi-ordering for monadically NIP ages](projects/monadic-nip-orbits/UNBOUNDED.md) | P25b | ⬜ | [✓](review/reports/r408.md#5-prior-work) |
| **49.** | [Full-dimensional nonuniform consistent flows on Galton–Watson trees](results/analysis-probability-and-optimization/s0012-gw-consistent-flow-dimension/PROOF.md) | S0012 | ✅ | [✓](review/reports/s0012.md#5-prior-work) |
| **50.** | [Strict dimension bounds for monotone sets of planar Brownian motion](projects/monotone-subsequences-of-walks/p5e-planar-restrictions.md) | P5e | ✅ | [✓](review/reports/r008.md#5-prior-work) |

### Complete tier rankings

The root table is a preview; every ranked contribution appears in the detailed ranking, the following tier pages, and the canonical ranking data.

- <a name="t1-signature-results"></a>[Tier 1. Signature results](integration/tiers/tier-1.md) (51)
- <a name="t2-landmark-results"></a>[Tier 2. Landmark results](integration/tiers/tier-2.md) (126)
- <a name="t3-distinguished-results"></a>[Tier 3. Distinguished results](integration/tiers/tier-3.md) (672)
- <a name="t4-flagships"></a>[Tier 4. Flagships](integration/tiers/tier-4.md) (697)
- <a name="t5-major-advances"></a>[Tier 5. Major advances](integration/tiers/tier-5.md) (267)
- <a name="t6-strong-general-results"></a>[Tier 6. Strong general results](integration/tiers/tier-6.md) (215)
- <a name="t7-strong-scoped-advances"></a>[Tier 7. Strong scoped advances](integration/tiers/tier-7.md) (91)
- <a name="t8-strong-specialized-results"></a>[Tier 8. Strong specialized results](integration/tiers/tier-8.md) (63)
- <a name="t9-substantial-contributions"></a>[Tier 9. Substantial contributions](integration/tiers/tier-9.md) (70)
- <a name="t10-solid-scoped-contributions"></a>[Tier 10. Solid scoped contributions](integration/tiers/tier-10.md) (25)
- <a name="t11-specialized-completions-and-partials"></a>[Tier 11. Specialized completions and partials](integration/tiers/tier-11.md) (31)
- <a name="t12-focused-refinements"></a>[Tier 12. Focused refinements](integration/tiers/tier-12.md) (28)
- <a name="t13-narrow-exact-results"></a>[Tier 13. Narrow exact results](integration/tiers/tier-13.md) (16)
- <a name="t14-companions-and-limited-advances"></a>[Tier 14. Companions and limited advances](integration/tiers/tier-14.md) (18)
<!-- generated:ranking:end -->

---

### Results by field

Each field covers both collections, including project chapters, partial results and follow-ups.

<!-- generated:fields:begin -->
Browse the [mathematical subject index](integration/subjects/README.md), derived from [MSC2020](https://msc2020.org/). Counts are by primary field; secondary tags provide cross-listing.

| Field | Primary entries | Tentative | Cross-listed |
|---|---:|---:|---:|
| [**Probability, stochastic processes & statistics**](integration/subjects/probability.md) | **543** | 10 | 228 |
| [**Stochastic geometry**](integration/subjects/stochastic-geometry.md) | **157** | 1 | 41 |
| [**Convex & discrete geometry**](integration/subjects/convex-discrete-geometry.md) | **331** | 10 | 165 |
| [**Graph theory & extremal combinatorics**](integration/subjects/graph-extremal.md) | **266** | 12 | 268 |
| [**Enumerative & algebraic combinatorics**](integration/subjects/enumerative-combinatorics.md) | **111** | 11 | 151 |
| [**Posets, set systems & matroids**](integration/subjects/posets-set-systems-matroids.md) | **106** | 6 | 82 |
| [**Logic & model theory**](integration/subjects/logic-model-theory.md) | **48** | 3 | 49 |
| [**Algebra & algebraic geometry**](integration/subjects/algebra-algebraic-geometry.md) | **167** | 8 | 189 |
| [**Number theory**](integration/subjects/number-theory.md) | **88** | 8 | 52 |
| [**Additive combinatorics**](integration/subjects/additive-combinatorics.md) | **53** | 1 | 17 |
| [**Functional, harmonic & operator analysis**](integration/subjects/functional-harmonic-operator.md) | **158** | 5 | 157 |
| [**Real & complex analysis, differential equations**](integration/subjects/real-complex-analysis-pde.md) | **151** | 5 | 172 |
| [**Geometry, topology & dynamics**](integration/subjects/geometry-topology-dynamics.md) | **98** | 4 | 175 |
| [**Algorithms & computational complexity**](integration/subjects/algorithms-complexity.md) | **51** | 10 | 73 |
| [**Optimization, games, coding & information**](integration/subjects/optimization-coding-information.md) | **39** | 10 | 133 |
| [**Applied mathematics & mathematical physics**](integration/subjects/applied-mathematics-physics.md) | **3** | 0 | 12 |
| **Total** | **2370** | 104 | 1964 |
<!-- generated:fields:end -->

---

### Project ranking

Project titles open the full chapter lists. The final column links to the leading proof. See [the project comparisons](projects/README.md) for the reasoning behind the order.

<!-- generated:projects:begin -->
| Project | ID | Chapters | Highest rank |
|---|---|---:|---:|
| **1.** [**Monotone subsequences of walks**](projects/monotone-subsequences-of-walks/README.md) | [P5](projects/monotone-subsequences-of-walks/README.md) | 8 | [P5a](projects/monotone-subsequences-of-walks/p5a-centered-walks.md) (#3) |
| **2.** [**Fractional Brownian persistence and conditioning**](projects/fractional-brownian-persistence-and-conditioning/README.md) | [P4](projects/fractional-brownian-persistence-and-conditioning/README.md) | 11 | [P4a](projects/fractional-brownian-persistence-and-conditioning/p4a-one-sided-survival.md) (#45) |
| **3.** [**Random convex hulls: variance and asymptotic expansions**](projects/random-convex-hulls/README.md) | [P19](projects/random-convex-hulls/README.md) | 5 | [R191](results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) (#6) |
| **4.** [**Linear extensions and order polytopes**](projects/linear-extensions-and-order-polytopes/README.md) | [P6](projects/linear-extensions-and-order-polytopes/README.md) | 10 | [P6a](projects/linear-extensions-and-order-polytopes/p6a-extremal-rates.md) (#32) |
| **5.** [**Random sandpiles and Smith laws**](projects/random-sandpiles-and-smith-laws/README.md) | [P8](projects/random-sandpiles-and-smith-laws/README.md) | 5 | [P8a](projects/random-sandpiles-and-smith-laws/p8a-connectivity-window.md) (#104) |
| **5.** [**Brownian ranks and first passage**](projects/brownian-ranks-and-first-passage/README.md) | [P10](projects/brownian-ranks-and-first-passage/README.md) | 8 | [P10a](projects/brownian-ranks-and-first-passage/p10a-laggard.md) (#61) |
| **7.** [**Input-queued switches: scheduling and heavy traffic**](projects/input-queued-switches/README.md) | [P18](projects/input-queued-switches/README.md) | 2 | [R223](results/analysis-probability-and-optimization/r223-input-switch-optimal-scaling/PROOF.md) (#130) |
| **8.** [**Monadic NIP: orbit growth, ages, reducts and MSO**](projects/monadic-nip-orbits/README.md) | [P25](projects/monadic-nip-orbits/README.md) | 4 | [P25a](projects/monadic-nip-orbits/EXPONENTIAL.md) (#28) |
| **9.** [**Extremal booksize**](projects/extremal-booksize/README.md) | [P7](projects/extremal-booksize/README.md) | 9 | [P7a](projects/extremal-booksize/p7a-linear-deficit.md) (#134) |
| **10.** [**Busemann–Petty section geometry and rigidity**](projects/busemann-petty-section-rigidity/README.md) | [P31](projects/busemann-petty-section-rigidity/README.md) | 5 | [P31a](projects/busemann-petty-section-rigidity/FIFTH.md) (#219) |
| **11.** [**Excursions in random Eulerian circuits**](projects/eulerian-circuit-excursions/README.md) | [P30](projects/eulerian-circuit-excursions/README.md) | 2 | [P30a](projects/eulerian-circuit-excursions/TORI.md) (#232) |
| **12.** [**Convex floating-body rigidity at one cut**](projects/convex-floating-body-rigidity/README.md) | [P29](projects/convex-floating-body-rigidity/README.md) | 2 | [P29a](projects/convex-floating-body-rigidity/UNIFORM.md) (#89) |
| **13.** [**Beurling closure and proper converting multipliers**](projects/beurling-closure-and-multipliers/README.md) | [P28](projects/beurling-closure-and-multipliers/README.md) | 2 | [P28a](projects/beurling-closure-and-multipliers/CLOSURE.md) (#167) |
| **14.** [**Cameron’s orbit-algebra questions**](projects/cameron-orbit-algebras/README.md) | [P27](projects/cameron-orbit-algebras/README.md) | 2 | [P27a](projects/cameron-orbit-algebras/PRIME-FORMS.md) (#107) |
| **15.** [**Rigidity and middle stresses with bounded missing faces**](projects/rigidity-and-middle-stresses/README.md) | [P26](projects/rigidity-and-middle-stresses/README.md) | 2 | [P26a](projects/rigidity-and-middle-stresses/RIGIDITY.md) (#34) |
| **16.** [**Agreement subtrees of random binary trees**](projects/agreement-subtrees/README.md) | [P23](projects/agreement-subtrees/README.md) | 2 | [R212](results/analysis-probability-and-optimization/r212-uniform-binary-agreement-subtrees/PROOF.md) (#122) |
| **17.** [**Constraint satisfaction for generic interleavings and rational intervals**](projects/interleaving-interval-csp/README.md) | [P34](projects/interleaving-interval-csp/README.md) | 2 | [P34a](results/graphs-and-algorithms/s0043-generic-interleaving-csp/PROOF.md) (#65) |
| **17.** [**Reducts and constraint satisfaction of the generic ordered poset**](projects/generic-ordered-poset-reducts/README.md) | [P35](projects/generic-ordered-poset-reducts/README.md) | 2 | [P35b](results/graphs-and-algorithms/s0040-generic-ordered-poset-csp/PROOF.md) (#98) |
| **19.** [**Monotonicity of random polytopes**](projects/random-polytope-monotonicity/README.md) | [P33](projects/random-polytope-monotonicity/README.md) | 4 | [R561](projects/random-polytope-monotonicity/r561-random-polytope-vertex-monotonicity/PROOF.md) (#74) |
| **20.** [**Rigidity of maximal sections of convex bodies**](projects/maximal-section-rigidity/README.md) | [P45](projects/maximal-section-rigidity/README.md) | 2 | [P45a](results/discrete-geometry-and-tilings/s0339-congruent-maximal-section-rigidity/PROOF.md) (#306) |
| **21.** [**High-dimensional random simplex volume: iid determinants and radial models**](projects/random-simplex-volume-radial-models/README.md) | [P43](projects/random-simplex-volume-radial-models/README.md) | 2 | [P43a](results/discrete-geometry-and-tilings/s0515-random-absolute-determinants/PROOF.md) (#317) |
| **22.** [**Two-parameter random walk zero counts and Brownian-sheet local time**](projects/two-parameter-walk-zero-counts/README.md) | [P39](projects/two-parameter-walk-zero-counts/README.md) | 3 | [P39a](results/analysis-probability-and-optimization/s0330-antidiagonal-local-time/PROOF.md) (#332) |
| **23.** [**Favourite sites of random walks: ties, persistence and planar counts**](projects/favourite-site-ties-and-persistence/README.md) | [P40](projects/favourite-site-ties-and-persistence/README.md) | 3 | [P40a](results/analysis-probability-and-optimization/s0381-favourite-site-tie-density/PROOF.md) (#470) |
| **24.** [**Lefschetz properties of ternary Gorenstein algebras with low-degree relations**](projects/ternary-lefschetz-low-degree-relations/README.md) | [P41](projects/ternary-lefschetz-low-degree-relations/README.md) | 3 | [P41a](results/algebra-and-coding/s0551-ternary-cubic-annihilator-wlp/PROOF.md) (#519) |
| **25.** [**Route quality and total length in geometric networks**](projects/geometric-network-efficiency/README.md) | [P22](projects/geometric-network-efficiency/README.md) | 3 | [P22a](projects/geometric-network-efficiency/stretch-length/PROOF.md) (#748) |
| **26.** [**Prime supports and deletion thresholds**](projects/prime-supports-and-deletion-thresholds/README.md) | [P16](projects/prime-supports-and-deletion-thresholds/README.md) | 2 | [P16a](projects/prime-supports-and-deletion-thresholds/p16a-prime-supports.md) (#37) |
| **26.** [**Discrepancy of digital and hybrid sequences**](projects/discrepancy-of-digital-and-hybrid-sequences/README.md) | [P15](projects/discrepancy-of-digital-and-hybrid-sequences/README.md) | 7 | [P15c](projects/discrepancy-of-digital-and-hybrid-sequences/p15c-discrepancy-lower-bounds.md) (#141) |
| **28.** [**Well-quasi-ordered graph ages**](projects/wqo-graph-ages/README.md) | [P21](projects/wqo-graph-ages/README.md) | 3 | [P21a](projects/wqo-graph-ages/profiles/PROOF.md) (#649) |
| **29.** [**Exact additive complements: arity and growth**](projects/exact-additive-completion/README.md) | [P32](projects/exact-additive-completion/README.md) | 4 | [R564](projects/exact-additive-completion/r564-exact-additive-complement-hierarchy/PROFILES.md) (#540) |
| **30.** [**Brownian convex hull approximation by time grids**](projects/brownian-hull-time-grid/README.md) | [P44](projects/brownian-hull-time-grid/README.md) | 2 | [P44a](results/analysis-probability-and-optimization/s0559-brownian-hull-grid-and-log-dimension/PROOF.md) (#797) |
| **31.** [**Strict spectral monotonicity of stationary Gaussian persistence exponents**](projects/gaussian-strict-spectral-monotonicity/README.md) | [P42](projects/gaussian-strict-spectral-monotonicity/README.md) | 2 | [P42a](results/analysis-probability-and-optimization/s0550-feldheim-feldheim-mukherjee-strict-ball-exponent/PROOF.md) (#811) |
| **32.** [**Named points and countable completions**](projects/named-points-countable-completions/README.md) | [P24](projects/named-points-countable-completions/README.md) | 2 | [P24b](projects/named-points-countable-completions/pouzet-countable-completion/PROOF.md) (#891) |
| **33.** [**Sárközy–Sós representation counts**](projects/sarkozy-sos-problem-7-1/README.md) | [P3](projects/sarkozy-sos-problem-7-1/README.md) | 7 | [P3a](projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) (#327) |
| **34.** [**Continuum growth and Poisson–Boolean first-passage speeds**](projects/continuum-growth-passage-speeds/README.md) | [P38](projects/continuum-growth-passage-speeds/README.md) | 2 | [P38a](results/analysis-probability-and-optimization/s0342-deijfen-exact-growth-speed/PROOF.md) (#350) |
| **35.** [**Metric polytope types and regular simplex-product subdivisions**](projects/metric-polytope-and-simplex-product-types/README.md) | [P37](projects/metric-polytope-and-simplex-product-types/README.md) | 2 | [P37a](results/discrete-geometry-and-tilings/s0216-vershik-fundamental-polytope-types/PROOF.md) (#389) |
| **36.** [**Coding-base dependence of Cantor harmonic measure**](projects/cantor-coding-harmonic-measure/README.md) | [P36](projects/cantor-coding-harmonic-measure/README.md) | 2 | [P36a](results/analysis-probability-and-optimization/s0085-cantor-coding-harmonic-singularity/PROOF.md) (#188) |
| **37.** [**Divisors in intervals**](projects/divisors-in-intervals/README.md) | [P11](projects/divisors-in-intervals/README.md) | 4 | [P11a](projects/divisors-in-intervals/p11a-eleven-divisors.md) (#178) |
| **37.** [**Quantitative Helly numbers**](projects/quantitative-helly-numbers/README.md) | [P9](projects/quantitative-helly-numbers/README.md) | 5 | [P9a](projects/quantitative-helly-numbers/p9a-uniform-bound.md) (#170) |
| **39.** [**Joint queue lengths and fluid limits in cyclic polling**](projects/cyclic-polling-laws/README.md) | [P20](projects/cyclic-polling-laws/README.md) | 2 | [P20b](projects/cyclic-polling-laws/renewal-large-switchovers/PROOF.md) (#837) |
| **40.** [**Random polynomial critical points**](projects/random-polynomial-critical-points/README.md) | [P12](projects/random-polynomial-critical-points/README.md) | 2 | [P12a](projects/random-polynomial-critical-points/p12a-root-pairing.md) (#580) |
| **41.** [**Random matching counts modulo integers**](projects/random-matching-counts-modulo-integers/README.md) | [P14](projects/random-matching-counts-modulo-integers/README.md) | 5 | [P14a](projects/random-matching-counts-modulo-integers/p14a-matching-residues.md) (#1105) |
| **41.** [**Colorful convex partitions**](projects/colorful-convex-partitions/README.md) | [P1](projects/colorful-convex-partitions/README.md) | 7 | [P1a](projects/colorful-convex-partitions/02-prime-groups.md) (#1086) |
| **43.** [**Speyer coefficients and Panzer identities**](projects/speyer-g-polynomial-and-panzer-n2/README.md) | [P2](projects/speyer-g-polynomial-and-panzer-n2/README.md) | 11 | [P2a](projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md) (#1207) |
| **44.** [**High dimensional Poisson cells**](projects/high-dimensional-poisson-cells/README.md) | [P17](projects/high-dimensional-poisson-cells/README.md) | 3 | [P17a](projects/high-dimensional-poisson-cells/p17a-zero-cell.md) (#1493) |
| **44.** [**Coplanarity on smooth manifolds**](projects/coplanarity-on-smooth-manifolds/README.md) | [P13](projects/coplanarity-on-smooth-manifolds/README.md) | 3 | [P13a](projects/coplanarity-on-smooth-manifolds/p13a-six-points.md) (#1348) |
<!-- generated:projects:end -->

---

### Review status

**Literature and novelty**

<!-- generated:review-status:begin -->
**2370 of 2370** ranked contributions have a linked novelty assessment, including **20 of the top 20**.
<!-- generated:review-status:end -->

A ✓ records a search for earlier work. It can lead to a known special case, a competing result or an unresolved priority question. The [literature notes](review/PRIOR-WORK.md#leading-results-and-related-work) describe the depth and limits of the searches. The [ledger](review/LEDGER.md) also preserves the original proof reports. AI assessments do not establish priority or constitute peer review.

Counterexamples, proof gaps, earlier references and formalizations are welcome. Please include the result ID and the relevant passage.

### Replaying the checks

To replay the Python checks, install the dependencies and run the replay script in a clean checkout. Use a separate output file to keep the recorded baseline intact.

~~~bash
python3 -m pip install -r review/requirements.txt
bash review/tools/replay_all.sh /tmp/kiwi-replay.tsv
~~~

Compare the output with the [original baseline](review/replay-baseline.tsv) and [archive requests](review/ARCHIVE-REQUESTS.md). A successful run only records that a script finished. The [additional checks](integration/computation-roles.tsv) include two C++ programs. Their build commands are in the corresponding drafts.

---

## Why this repository exists & how it was built

I started running experiments to test new AI models' capabilities on open mathematical problems — primarily developing and internally refereeing proofs with **GPT-6.2** agents through my personal **Dot** since its release in Europe — and the collection simply grew too large and interesting not to share publicly in case parts of it help move mathematics forward. I first tried researching a few difficult problems in depth, which became the three multi-theorem projects, and afterwards launched a campaign that optimized for breadth, which produced the standalone results.

Rigorous pruning, prior-art/scope triage, and repository organization and documentation were performed with **Gemini 4 Neon** (backed by dedicated literature and hold-resolution reviews), followed by strict multi-pass pre-release scrutiny by a **Dot (GPT-6.2)** agent (mathematical correctness and live replay verification across all 3 projects and the 134 standalone entries then on the main shelf) to verify the correctness and integrity of the repository. Earlier work I contributed under `@aadrianvv` to Cinna Davis's [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) is **not** copied or double-counted in this repository.

The December research campaign is labelled **Astra 6.3**. Campaign names describe the collections. The [catalog](catalog.tsv) groups related chapters into projects. The [source map](integration/README.md) records the release history and [prior-work notes](review/PRIOR-WORK.md) explain changes in scope.

---

## How to cite

For the **v2.0.0 release**, cite the archived version on Zenodo.

> Vázquez Velasco, Adrián (2026). *kiwi-math-slopdrop* (v2.0.0). Zenodo. [https://doi.org/10.5281/zenodo.25137867](https://doi.org/10.5281/zenodo.25137867)

```bibtex
@misc{vazquez_2026_25137867,
  author       = {Vázquez Velasco, Adrián},
  title        = {{kiwi-math-slopdrop}},
  year         = {2026},
  howpublished = {Zenodo, v2.0.0},
  doi          = {10.5281/zenodo.25137867},
  url          = {https://doi.org/10.5281/zenodo.25137867}
}
```

For **one result**, include its stable ID, manuscript title and a permalink to the version you read. Open the manuscript on GitHub and press **Y** to pin the URL to that commit. Ranks can change.

For the **collection as a whole**, use [10.5281/zenodo.25137866](https://doi.org/10.5281/zenodo.25137866). This DOI always points to the latest archived release.

[Citation metadata](CITATION.cff) | [Zenodo BibTeX export](https://zenodo.org/records/25137867/export/bibtex)

## License

Proofs and text are released under **CC BY 4.0**. Code and verification scripts are released under **MIT**. See [LICENSE](LICENSE).

[Methodology](METHODOLOGY.md) | [Exclusions](EXCLUSIONS.md)
