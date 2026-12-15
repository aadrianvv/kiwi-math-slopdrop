# kiwi-math-slopdrop

[![DOI for all versions](https://zenodo.org/badge/DOI/10.5281/zenodo.25137866.svg)](https://doi.org/10.5281/zenodo.25137866)

AI-assisted proofs, counterexamples and partial results in discrete mathematics, probability, number theory and geometry. Maintained by **Adrián Vázquez Velasco** ([`@aadrianvv`](https://github.com/aadrianvv)).

**[All results by rank](#all-results-by-rank) | [Results by field](#results-by-field) | [Projects](#project-ranking) | [Review status](#review-status) | [Detailed ranking](RANKING.md) | [Cite](#how-to-cite)**

<!-- generated:notice:begin -->
> [!IMPORTANT]
> **These are proposed proofs.** The ranking assumes the claims hold. A ✓ in **Rev.** links to a literature review assessing novelty, including any known overlap. See **Status** for [Lean verification](formalization/SCOPES.md).
<!-- generated:notice:end -->

## Research highlights

**Proposed proofs with linked literature reviews**

- **[A polynomial bound for reducing a lattice and its dual at once](results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/PROOF.md).** For every fixed $\epsilon>0$, the [separately reviewed bound](review/notes/r189-small-peels.md) would give every rank-$n$ Euclidean lattice a basis with $\|b_i\|\,\|b_i^*\|\le C_\epsilon n^{16+\epsilon}$ for every dual pair. This improves the previous quasipolynomial estimate. It is an existence result, not a polynomial-time algorithm.
- **[The Abraham–Bonnet–Kubiś conjecture](results/posets-and-topology/r190-abk-wqo-decomposition/PROOF.md).** Every well-quasi-order would split into countably many better-quasi-orders, in ZFC and with no cardinality restriction.
- **[The Bárány–Reitzner variance conjecture](results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md).** For random convex hulls in any convex body, the thin layer of small caps near the boundary would determine the order of the volume and face-count variances, in every dimension $d\ge 2$.
- **[The sharp finite bound behind Erdős #786](results/number-theory-and-additive/r199-erdos-786-finite-product-density/PROOF.md).** How much of $[N]$ can you keep if equal products of distinct factors must use equally many factors? The proposed optimum is about **82.85%**; near-extremizers are close to Tao’s construction.
- **[An optimal alphabet for synchronization strings](results/algebra-and-coding/r209-synchronization-string-alphabet/PROOF.md).** A deterministic construction would match the known alphabet lower bound, $\Theta(\epsilon^{-3/2})$, for arbitrarily long strings used to handle insertions and deletions.

**Fully checked in Lean 4**

- ✅ **[Increasing subsequences of random walks](projects/monotone-subsequences-of-walks/p5a-centered-walks.md).** The sharp scale is $\sqrt n$ times a logarithmic power: **3/2** for the simple symmetric walk and **3/4** for Gaussian increments.
- ✅ **[The Ahlswede–Cai–Zhang conjecture](results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/PROOF.md).** If every set in one family meets every set in another in exactly $t$ elements, Lean verifies the largest possible product of family sizes and all equality cases.
- ✅ **[Valtr’s large-hole conjecture](results/discrete-geometry-and-tilings/r052-large-holes-in-even-dimensions/PROOF.md).** In the remaining even dimensions, a sufficiently large point set in general position contains an arbitrarily large empty convex set, provided each simplex on its points contains at most a fixed number of other points.
- ✅ **[Sárközy–Sós on constant representation counts](projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md).** The positive weights that give a constant number of representations of every sufficiently large integer are classified by cyclic tilings. Weights $(1,2,32)$ can give exactly four representations.

---

## Release Overview

**806 ranked contributions** comprise **663 standalone entries** and **143 chapters** in **31 projects**.

<!-- generated:overview:begin -->
<table>
<thead>
<tr><th rowspan="2" align="left">Collection</th><th colspan="3">Catalog entries</th><th rowspan="2">Ranked</th></tr>
<tr><th>Original<br>by GPT-6.2</th><th>Added<br>by Astra 6.3</th><th>Total</th></tr>
</thead>
<tbody>
<tr><td><a href="#project-ranking"><b>Deep multi-theorem projects</b></a></td><td align="right">3</td><td align="right">28</td><td align="right"><b>31</b></td><td align="right">143</td></tr>
<tr><td><a href="results/README.md"><b>Results on externally posed problems</b></a></td><td align="right">151</td><td align="right">324</td><td align="right"><b>475</b></td><td align="right">475</td></tr>
<tr><td><a href="bijections-and-methods/README.md"><b>Requested proofs, bijections and algorithms</b></a></td><td align="right">16</td><td align="right">1</td><td align="right"><b>17</b></td><td align="right">17</td></tr>
<tr><td><a href="partials/README.md"><b>Partial theorems</b></a></td><td align="right">40</td><td align="right">70</td><td align="right"><b>110</b></td><td align="right">110</td></tr>
<tr><td><a href="self-posed/README.md"><b>Self-posed follow-ups</b></a></td><td align="right">31</td><td align="right">30</td><td align="right"><b>61</b></td><td align="right">61</td></tr>
<tr><td><a href="#all-results-by-rank"><b>Total</b></a></td><td align="right">241</td><td align="right">453</td><td align="right"><b>694</b></td><td align="right">806</td></tr>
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
<tr><td><a href="#t1-signature-results">1.&nbsp;Signature&nbsp;results</a></td><td align="right"><b>38</b></td><td align="right">30</td><td align="right">0</td><td align="right">0</td><td align="right">8</td></tr>
<tr><td><a href="#t2-landmark-results">2.&nbsp;Landmark&nbsp;results</a></td><td align="right"><b>45</b></td><td align="right">40</td><td align="right">0</td><td align="right">0</td><td align="right">5</td></tr>
<tr><td><a href="#t3-distinguished-results">3.&nbsp;Distinguished&nbsp;results</a></td><td align="right"><b>138</b></td><td align="right">132</td><td align="right">0</td><td align="right">0</td><td align="right">6</td></tr>
<tr><td><a href="#t4-flagships">4.&nbsp;Flagships</a></td><td align="right"><b>132</b></td><td align="right">124</td><td align="right">1</td><td align="right">0</td><td align="right">7</td></tr>
<tr><td><a href="#t5-major-advances">5.&nbsp;Major&nbsp;advances</a></td><td align="right"><b>102</b></td><td align="right">83</td><td align="right">3</td><td align="right">0</td><td align="right">16</td></tr>
<tr><td><a href="#t6-strong-general-results">6.&nbsp;Strong&nbsp;general&nbsp;results</a></td><td align="right"><b>88</b></td><td align="right">68</td><td align="right">2</td><td align="right">2</td><td align="right">16</td></tr>
<tr><td><a href="#t7-strong-scoped-advances">7.&nbsp;Strong&nbsp;scoped&nbsp;advances</a></td><td align="right"><b>51</b></td><td align="right">42</td><td align="right">6</td><td align="right">1</td><td align="right">2</td></tr>
<tr><td><a href="#t8-strong-specialized-results">8.&nbsp;Strong&nbsp;specialized&nbsp;results</a></td><td align="right"><b>41</b></td><td align="right">40</td><td align="right">0</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="#t9-substantial-contributions">9.&nbsp;Substantial&nbsp;contributions</a></td><td align="right"><b>56</b></td><td align="right">51</td><td align="right">2</td><td align="right">1</td><td align="right">2</td></tr>
<tr><td><a href="#t10-solid-scoped-contributions">10.&nbsp;Solid&nbsp;scoped&nbsp;contributions</a></td><td align="right"><b>24</b></td><td align="right">19</td><td align="right">4</td><td align="right">1</td><td align="right">0</td></tr>
<tr><td><a href="#t11-specialized-completions-and-partials">11.&nbsp;Specialized&nbsp;completions&nbsp;and&nbsp;partials</a></td><td align="right"><b>29</b></td><td align="right">26</td><td align="right">2</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="#t12-focused-refinements">12.&nbsp;Focused&nbsp;refinements</a></td><td align="right"><b>28</b></td><td align="right">27</td><td align="right">1</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><a href="#t13-narrow-exact-results">13.&nbsp;Narrow&nbsp;exact&nbsp;results</a></td><td align="right"><b>16</b></td><td align="right">16</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><a href="#t14-companions-and-limited-advances">14.&nbsp;Companions&nbsp;and&nbsp;limited&nbsp;advances</a></td><td align="right"><b>18</b></td><td align="right">18</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><b>Total</b></td><td align="right"><b>806</b></td><td align="right">716</td><td align="right">21</td><td align="right">5</td><td align="right">64</td></tr>
</tbody>
</table>
<!-- generated:rank-bands:end -->

### Reading the tables

**Status** shows the proof method and the extent of [Lean verification](formalization/SCOPES.md) for the ranked claim.

- ⬜ Written proof without bundled checks — ⚙️ Written proof with supplementary checks — 🖥️ A proof step relies on computation or a certificate
- 🟡 Partial Lean 4 — 🟢 Partial Lean 4 with computer checks completing the argument — ✅ Full Lean 4 coverage

A ✓ in **Rev.** opens the literature assessment for that result. A dash means no assessment is linked. [Original computation roles](review/computation-roles.tsv) | [Additional computation roles](integration/computation-roles.tsv)

**IDs** follow the original codes for waves (W3.7), audits (A.C3) and project chapters (P5a). New standalone contributions use R codes. Tied results share a rank, as in 1, 2, 2, 4. [Ranking and scope notes](RANKING.md) | [Full data](integration/ranking.tsv)

---

### All results by rank

<!-- generated:ranking:begin -->
| # | Result | ID | Status | Rev. |
|---:|:---|:---:|:---:|:---:|
| | <a name="t1-signature-results"></a>**Tier 1. Signature results** (38) | | | |
| **1.** | [Polynomial simultaneous reduction of a lattice and its dual](results/discrete-geometry-and-tilings/r189-seysen-polynomial-reduction/PROOF.md) | R189 | ⚙️ | [✓](review/reports/r189.md#5-prior-work) |
| **2.** | [The Abraham–Bonnet–Kubiś conjecture: every WQO is σ-BQO](results/posets-and-topology/r190-abk-wqo-decomposition/PROOF.md) | R190 | ⬜ | [✓](review/reports/r190.md#5-prior-work) |
| **3.** | [Sharp log powers for increasing subsequences in centered walks](projects/monotone-subsequences-of-walks/p5a-centered-walks.md) | P5a | ✅ | [✓](review/reports/r009.md#5-prior-work) |
| **4.** | [Exact projections of Gorenstein Hilbert vectors](results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) | R401 | ⬜ | [✓](review/reports/r401.md#5-prior-work) |
| **4.** | [Gorenstein Hilbert functions in codimension four are unimodal](results/algebra-and-coding/r402-codimension-four-unimodality/PROOF.md) | R402 | ⬜ | [✓](review/reports/r402.md#5-prior-work) |
| **6.** | [The Bárány–Reitzner wet-part variance conjecture in all dimensions](results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) | R191 | ⬜ | [✓](review/reports/r191.md#5-prior-work) |
| **7.** | [Stauffer’s exact near-critical cluster-size profile](results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/PROOF.md) | R404 | ⬜ | [✓](review/reports/r404.md#5-prior-work) |
| **8.** | [Minimum volume product for real subspaces of Lᵖ, 1 < p < 2](results/discrete-geometry-and-tilings/r192-lp-subspaces-volume-product/PROOF.md) | R192 | ⬜ | [✓](review/reports/r192.md#5-prior-work) |
| **9.** | [Exponential Riesz bases on convex domains](results/analysis-probability-and-optimization/r403-riesz-bases-convex-domains/PROOF.md) | R403 | ⬜ | [✓](review/reports/r403.md#5-prior-work) |
| **10.** | [Asymptotics for graphical partitions and dominance probabilities](results/enumerative-combinatorics/r007-graphical-partitions-and-dominance/PROOF.md) | R007 | ⚙️ | [✓](review/reports/r007.md#5-prior-work) |
| **11.** | [Translinearity implies bounded merge-width](results/graphs-and-algorithms/r399-translinear-merge-width/PROOF.md) | R399 | ⬜ | [✓](review/reports/r399.md#5-prior-work) |
| **12.** | [Sharp order for discrete slicing in every codimension](results/discrete-geometry-and-tilings/r193-sharp-discrete-slicing/PROOF.md) | R193 | ⬜ | [✓](review/reports/r193.md#5-prior-work) |
| **13.** | [Triangular one-arm and cluster-diameter asymptotics](results/analysis-probability-and-optimization/r398-triangular-one-arm/PROOF.md) | R398 | ⬜ | [✓](review/reports/r398.md#5-prior-work) |
| **13.** | [Goldberg’s exact holomorphic constant and extremizers](results/analysis-probability-and-optimization/r400-goldberg-holomorphic-constant/PROOF.md) | R400 | 🖥️ | [✓](review/reports/r400.md#5-prior-work) |
| **15.** | [Kahn’s fixed-size conjecture at every divisible order](results/graphs-and-algorithms/r549-kahn-fixed-size-independent-sets/PROOF.md) | R549 | ⚙️ | [✓](review/reports/r549.md#5-prior-work) |
| **16.** | [Equal products of distinct factors: sharp finite density and stability](results/number-theory-and-additive/r199-erdos-786-finite-product-density/PROOF.md) | R199 | ⬜ | [✓](review/reports/r199.md#5-prior-work) |
| **17.** | [Polylogarithmic approximation for embeddings into fixed graph topologies](results/graphs-and-algorithms/r412-fixed-host-metric-embedding/PROOF.md) | R412 | ⬜ | [✓](review/reports/r412.md#5-prior-work) |
| **18.** | [The Ahlswede–Cai–Zhang constant union conjecture and equality cases](results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/PROOF.md) | R011 | ✅ | [✓](review/reports/r011.md#5-prior-work) |
| **19.** | [A leading constant for real-root avoidance in iid Kac polynomials](self-posed/r033-real-root-avoidance-with-iid-coefficients/PROOF.md) | R033 | ⬜ | [✓](review/reports/r033.md#5-prior-work) |
| **19.** | [Valtr’s large-hole conjecture in even dimensions](results/discrete-geometry-and-tilings/r052-large-holes-in-even-dimensions/PROOF.md) | R052 | ✅ | [✓](review/reports/r052.md#5-prior-work) |
| **21.** | [A universal subsequence exponent for walks with fixed covariance](projects/monotone-subsequences-of-walks/p5d-fixed-covariance.md) | P5d | ✅ | [✓](review/reports/r006.md#5-prior-work) |
| **22.** | [Monadic NIP and exponential orbit growth](projects/monadic-nip-orbits/EXPONENTIAL.md) | P25a | ⬜ | [✓](review/reports/r407.md#5-prior-work) |
| **23.** | [Analytic Jordan curves preserved by rational maps](results/analysis-probability-and-optimization/r405-analytic-invariant-jordan-curves/PROOF.md) | R405 | ⬜ | [✓](review/reports/r405.md#5-prior-work) |
| **24.** | [An absolute order cutoff for the Upper Matching Conjecture](results/graphs-and-algorithms/r552-upper-matching-catalan-range/ABSOLUTE.md) | R552 | ⚙️ | [✓](review/reports/r552.md#5-prior-work) |
| **25.** | [Sharp rates for linear extension counts at every comparability density](projects/linear-extensions-and-order-polytopes/p6a-extremal-rates.md) | P6a | ✅ | [✓](review/reports/r012.md#5-prior-work) |
| **26.** | [Higher generic rigidity without large missing faces](projects/rigidity-and-middle-stresses/RIGIDITY.md) | P26a | ⬜ | [✓](review/reports/r419.md#5-prior-work) |
| **26.** | [Natural affine reconstruction from middle stresses](projects/rigidity-and-middle-stresses/AFFINE.md) | P26b | ⬜ | [✓](review/reports/r420.md#5-prior-work) |
| **28.** | [Three rays for the zeros and one-points of an entire function](results/analysis-probability-and-optimization/r406-eremenko-three-rays/PROOF.md) | R406 | ⬜ | [✓](review/reports/r406.md#5-prior-work) |
| **29.** | [Growth exponents in Erdős 983(ii) on prime supports](projects/prime-supports-and-deletion-thresholds/p16a-prime-supports.md) | P16a | ✅ | [✓](review/reports/r015.md#5-prior-work) |
| **30.** | [Joint Gaussian approximation for random hulls, including unbounded log-concave laws](projects/random-convex-hulls/r551-random-hull-mixed-gaussian/LOG-CONCAVE.md) | R551 | ⬜ | [✓](review/reports/r551.md#5-prior-work) |
| **31.** | [Exceptional percolation local time, full support and Minkowski content](results/analysis-probability-and-optimization/r410-exceptional-percolation-local-time/PROOF.md) | R410 | ⬜ | [✓](review/reports/r410.md#5-prior-work) |
| **32.** | [Karlin’s endpoint conjecture for the finite-interval Landau–Kolmogorov problem](results/analysis-probability-and-optimization/r411-karlin-endpoint/PROOF.md) | R411 | 🖥️ | [✓](review/reports/r411.md#5-prior-work) |
| **33.** | [Sharp fastest intrinsic-volume approximation by random hulls](projects/random-convex-hulls/r550-random-hull-intrinsic-deficit/SECOND-LOG.md) | R550 | ⬜ | [✓](review/reports/r550.md#5-prior-work) |
| **34.** | [A power-saving asymptotic for one-sided fractional Brownian survival](projects/fractional-brownian-persistence-and-conditioning/p4a-one-sided-survival.md) | P4a | ✅ | [✓](review/reports/r020.md#5-prior-work) |
| **35.** | [Existence of both exponential orbital-growth limits](results/posets-and-topology/r418-cameron-orbital-growth-limits/PROOF.md) | R418 | ⬜ | [✓](review/reports/r418.md#5-prior-work) |
| **36.** | [The critical summability spectrum for Eremenko’s deficiencies](results/analysis-probability-and-optimization/r417-eremenko-deficiency-spectrum/PROOF.md) | R417 | ⬜ | [✓](review/reports/r417.md#5-prior-work) |
| **37.** | [Labelled well-quasi-ordering for monadically NIP ages](projects/monadic-nip-orbits/UNBOUNDED.md) | P25b | ⬜ | [✓](review/reports/r408.md#5-prior-work) |
| **38.** | [Strict dimension bounds for monotone sets of planar Brownian motion](projects/monotone-subsequences-of-walks/p5e-planar-restrictions.md) | P5e | ✅ | [✓](review/reports/r008.md#5-prior-work) |
| | <a name="t2-landmark-results"></a>**Tier 2. Landmark results** (45) | | | |
| **39.** | [Sharp frequency-cutoff bounds for Ornstein’s mixed derivative and Korn’s inequality](results/analysis-probability-and-optimization/r194-ornstein-korn-cutoff/PROOF.md) | R194 | ⬜ | [✓](review/reports/r194.md#5-prior-work) |
| **40.** | [The classical covering product can be superexponentially small](results/discrete-geometry-and-tilings/r195-classical-covering-product/PROOF.md) | R195 | ⬜ | [✓](review/reports/r195.md#5-prior-work) |
| **41.** | [Polar sets for pivotal and spectral samples on planar lattices](results/analysis-probability-and-optimization/r414-percolation-polar-sets/PROOF.md) | R414 | ⬜ | [✓](review/reports/r414.md#5-prior-work) |
| **42.** | [The Brownian laggard exponent has a larger constant than predicted](projects/brownian-ranks-and-first-passage/p10a-laggard.md) | P10a | 🖥️ | [✓](review/reports/r014.md#5-prior-work) |
| **43.** | [Only rotations and reflections preserve uniform Fourier convergence](results/analysis-probability-and-optimization/r409-olevskii-uniform-fourier-homeomorphisms/PROOF.md) | R409 | ⬜ | [✓](review/reports/r409.md#5-prior-work) |
| **44.** | [A categorical Seese-type MSO dichotomy](projects/monadic-nip-orbits/MSO.md) | P25d | ⬜ | [✓](review/reports/r475.md#5-prior-work) |
| **45.** | [Unconditional strict asymmetry in Molchan–Khokhlov persistence](projects/fractional-brownian-persistence-and-conditioning/p4b-integrated-persistence.md) | P4b | ✅ | [✓](review/reports/r024.md#5-prior-work) |
| **46.** | [Which cuts factor the Brownian web?](results/analysis-probability-and-optimization/r424-brownian-web-cuts/PROOF.md) | R424 | ⬜ | [✓](review/reports/r424.md#5-prior-work) |
| **46.** | [Sharp low-density mixing and cutoff profiles on constrained Ising tori](results/analysis-probability-and-optimization/r426-kcip-low-density-mixing/PROOF.md) | R426 | ⬜ | [✓](review/reports/r426.md#5-prior-work) |
| **48.** | [Optimal alphabet order for synchronization strings](results/algebra-and-coding/r209-synchronization-string-alphabet/PROOF.md) | R209 | ⬜ | [✓](review/reports/r209.md#5-prior-work) |
| **49.** | [Turán–Erőd’s finite-power width conjecture](results/analysis-probability-and-optimization/r421-turan-erod-finite-power-width/PROOF.md) | R421 | ⬜ | [✓](review/reports/r421.md#5-prior-work) |
| **50.** | [Sharp adaptive coverage for random row sets in fixed Latin squares](results/number-theory-and-additive/r553-random-cyclic-progression-covers/SHARP-COVERAGE.md) | R553 | ⚙️ | [✓](review/reports/r553.md#5-prior-work) |
| **51.** | [The primitive permutation groups at exponential rate two](results/posets-and-topology/r430-braunfeld-rate-two/PROOF.md) | R430 | ⬜ | [✓](review/reports/r430.md#5-prior-work) |
| **52.** | [The labelled orbital-growth spectrum below the golden ratio](results/posets-and-topology/r439-labelled-orbit-growth-spectrum/PROOF.md) | R439 | ⬜ | [✓](review/reports/r439.md#5-prior-work) |
| **53.** | [Dimension-only small-cap rigidity for convex floating bodies](projects/convex-floating-body-rigidity/UNIFORM.md) | P29a | ⬜ | [✓](review/reports/r449.md#5-prior-work) |
| **54.** | [Which compact sets support the classical Müntz criterion?](results/analysis-probability-and-optimization/r196-muntz-null-classification/PROOF.md) | R196 | ⬜ | [✓](review/reports/r196.md#5-prior-work) |
| **55.** | [FA-1f front fluctuations and sharp mixing profiles](results/analysis-probability-and-optimization/r438-fa1f-profile-speed/PROOF.md) | R438 | ⬜ | [✓](review/reports/r438.md#5-prior-work) |
| **56.** | [The sandpile group law at the random graph connectivity threshold](projects/random-sandpiles-and-smith-laws/p8a-connectivity-window.md) | P8a | ⚙️ | [✓](review/reports/r002.md#5-prior-work) |
| **57.** | [Prime linear forms in orbit algebras](projects/cameron-orbit-algebras/PRIME-FORMS.md) | P27a | ⬜ | [✓](review/reports/r435.md#5-prior-work) |
| **57.** | [Polynomiality for transitive orbit algebras](projects/cameron-orbit-algebras/TRANSITIVE.md) | P27b | ⬜ | [✓](review/reports/r436.md#5-prior-work) |
| **59.** | [Scaling limits for Brownian rank persistence and leadership](projects/brownian-ranks-and-first-passage/p10c-rank-persistence.md) | P10c | ⬜ | [✓](review/reports/r016.md#5-prior-work) |
| **60.** | [Real signs for prescribed Fourier moduli](results/analysis-probability-and-optimization/r445-olevskii-fourier-signs/PROOF.md) | R445 | ⬜ | [✓](review/reports/r445.md#5-prior-work) |
| **61.** | [Mutual singularity of pivotal and spectral sample laws](results/analysis-probability-and-optimization/r422-percolation-pivotal-spectral-singularity/PROOF.md) | R422 | ⬜ | [✓](review/reports/r422.md#5-prior-work) |
| **62.** | [Boundary-sensitive approximation for maximum induced expanders](results/graphs-and-algorithms/r554-maximum-induced-expander/SPECTRAL-BOUNDARY.md) | R554 | ⚙️ | [✓](review/reports/r554.md#5-prior-work) |
| **63.** | [A computable growth exponent for agreement subtrees of independent uniform binary trees](results/analysis-probability-and-optimization/r212-uniform-binary-agreement-subtrees/PROOF.md) | R212 | ⬜ | [✓](review/reports/r212.md#5-prior-work) |
| **64.** | [The colored strong Lefschetz conjecture fails even for balanced simplicial 4-polytopes](results/discrete-geometry-and-tilings/r431-balanced-colored-lefschetz/PROOF.md) | R431 | ⬜ | [✓](review/reports/r431.md#5-prior-work) |
| **65.** | [Optimal queue-size scaling for input-queued switches with arbitrary traffic](results/analysis-probability-and-optimization/r223-input-switch-optimal-scaling/PROOF.md) | R223 | ⬜ | [✓](review/reports/r223.md#5-prior-work) |
| **66.** | [Sharp worst-case additive-complement order at regularly varying growth](results/number-theory-and-additive/r555-lorentz-regular-variation/PROOF.md) | R555 | ⬜ | [✓](review/reports/r555.md#5-prior-work) |
| **67.** | [The Erdős–Rothschild book problem with a linear edge deficit](projects/extremal-booksize/p7a-linear-deficit.md) | P7a | ✅ | [✓](review/reports/r023.md#5-prior-work) |
| **68.** | [One finitely branched solution of a polynomial second-order equation](results/analysis-probability-and-optimization/r441-polynomial-second-order/PROOF.md) | R441 | ⬜ | [✓](review/reports/r441.md#5-prior-work) |
| **69.** | [Sharp discrepancy for digital nets and sequences of bounded quality](projects/discrepancy-of-digital-and-hybrid-sequences/p15c-discrepancy-lower-bounds.md) | P15c | ✅ | [✓](review/reports/r065.md#5-prior-work) |
| **70.** | [Higher-order terms for extra cube vertices in random spans](partials/r042-extra-cube-vertices-in-random-spans/PROOF.md) | R042 | ⬜ | [✓](review/reports/r042.md#5-prior-work) |
| **71.** | [A leading constant for Gaussian Kac polynomials with no real roots](self-posed/r031-finite-gaussian-kac-polynomials/PROOF.md) | R031 | ⬜ | [✓](review/reports/r031.md#5-prior-work) |
| **72.** | [Rough-quad pivotal means and triangular spectral lower tails](results/analysis-probability-and-optimization/r465-percolation-rough-quad-mean-tail/PROOF.md) | R465 | ⬜ | [✓](review/reports/r465.md#5-prior-work) |
| **73.** | [Almost regularity of spanning-tree maximizers in dense and sparse bands](results/graphs-and-algorithms/r556-boesch-spanning-tree-maximizers/BELOW.md) | R556 | 🖥️ | [✓](review/reports/r556.md#5-prior-work) |
| **74.** | [Fáry–Rédei outer symmetry: global order and sharp fixed-excess bounds](results/discrete-geometry-and-tilings/r415-fary-redei-outer-symmetry/PROOF.md) | R415 | ⬜ | [✓](review/reports/r415.md#5-prior-work) |
| **75.** | [Every period sequence is realized by a convex rational polytope](results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md) | W3.7 | ✅ | [✓](review/reports/wave-3-7.md#5-prior-work) |
| **76.** | [Strict monotonicity of symmetric rendezvous on complete graphs](results/analysis-probability-and-optimization/r487-anderson-weber-adjacent/PROOF.md) | R487 | 🖥️ | [✓](review/reports/r487.md#5-prior-work) |
| **77.** | [Kátai’s shifted congruences for Gaussian integers and number fields](results/number-theory-and-additive/r466-katai-gaussian-shifted-congruences/PROOF.md) | R466 | ⬜ | [✓](review/reports/r466.md#5-prior-work) |
| **78.** | [A bounded orthonormal basis admitting absolutely summable coefficients after reparametrization](results/analysis-probability-and-optimization/r456-olevskii-bounded-orthonormal/PROOF.md) | R456 | ⬜ | [✓](review/reports/r456.md#5-prior-work) |
| **79.** | [Beurling closure without polynomial approximation](projects/beurling-closure-and-multipliers/CLOSURE.md) | P28a | ⬜ | [✓](review/reports/r442.md#5-prior-work) |
| **79.** | [Beurling’s proper converting multipliers need not be dense](projects/beurling-closure-and-multipliers/MULTIPLIERS.md) | P28b | ⬜ | [✓](review/reports/r443.md#5-prior-work) |
| **81.** | [A uniform bound for quantitative lattice Helly numbers](projects/quantitative-helly-numbers/p9a-uniform-bound.md) | P9a | ✅ | [✓](review/reports/r005.md#5-prior-work) |
| **82.** | [Sharp modulus thresholds for null images in metric targets](results/analysis-probability-and-optimization/r469-sard-doubling-targets/PROOF.md) | R469 | ⬜ | [✓](review/reports/r469.md#5-prior-work) |
| **83.** | [The uniform order of the half-line Landau–Kolmogorov constants](results/analysis-probability-and-optimization/r444-stechkin-half-line/PROOF.md) | R444 | ⬜ | [✓](review/reports/r444.md#5-prior-work) |
| | <a name="t3-distinguished-results"></a>**Tier 3. Distinguished results** (138) | | | |
| **84.** | [Ford’s interval-divisor conjecture fails at eleven divisors](projects/divisors-in-intervals/p11a-eleven-divisors.md) | P11a | ✅ | [✓](review/reports/r025.md#5-prior-work) |
| **85.** | [A missing midpoint and NP-complete monomial support for Kronecker products](results/enumerative-combinatorics/r485-kronecker-monomial/PROOF.md) | R485 | ⬜ | [✓](review/reports/r485.md#5-prior-work) |
| **86.** | [Cameron’s sharp primitive labelled orbit-growth bound](results/posets-and-topology/r437-cameron-primitive-labelled-growth/PROOF.md) | R437 | ⬜ | [✓](review/reports/r437.md#5-prior-work) |
| **87.** | [Undecidability in one fixed dimension for saturated linear dynamics](results/analysis-probability-and-optimization/r201-matrix-saturation-undecidability/PROOF.md) | R201 | ⚙️ | [✓](review/reports/r201.md#5-prior-work) |
| **88.** | [Undecidable queueing stability with infinite buffers and positive service times](results/analysis-probability-and-optimization/r224-clean-priority-stability/PROOF.md) | R224 | ⚙️ | [✓](review/reports/r224.md#5-prior-work) |
| **89.** | [A superpolylogarithmic obstruction for triangulation flips and local branch rotations](results/analysis-probability-and-optimization/r280-aldous-triangulation-rotation/PROOF.md) | R280 | ⚙️ | [✓](review/reports/r280.md#5-prior-work) |
| **90.** | [Sharp online exponent for embedding ultrametrics into Euclidean space](results/graphs-and-algorithms/r433-online-ultrametric-embedding/PROOF.md) | R433 | ⬜ | [✓](review/reports/r433.md#5-prior-work) |
| **91.** | [Quadratic facet growth for cubical spheres](results/discrete-geometry-and-tilings/r432-cubical-quadratic-facets/PROOF.md) | R432 | ⬜ | [✓](review/reports/r432.md#5-prior-work) |
| **92.** | [Anti-Hadamard matrices and consecutive binary determinants at every order](results/algebra-and-coding/r210-anti-hadamard-all-orders/PROOF.md) | R210 | ⚙️ | [✓](review/reports/r210.md#5-prior-work) |
| **93.** | [A half-exponent lower bound for distinct spanning-tree counts](results/graphs-and-algorithms/r557-hamilton-deletion-tree-spectra/HALF-EXPONENT.md) | R557 | ⚙️ | [✓](review/reports/r557.md#5-prior-work) |
| **94.** | [Cubical h-positivity for facewise cube maps](results/discrete-geometry-and-tilings/r470-cubical-long-h-positivity/PROOF.md) | R470 | ⬜ | [✓](review/reports/r470.md#5-prior-work) |
| **95.** | [Global convergence of the centroid-body iteration](self-posed/r294-centroid-body-iteration/PROOF.md) | R294 | ⬜ | [✓](review/reports/r294.md#5-prior-work) |
| **96.** | [Equal Fourier magnitudes and opposite winding at positive Hölder regularity](results/analysis-probability-and-optimization/r464-brezis-hearing-degree/PROOF.md) | R464 | ⬜ | [✓](review/reports/r464.md#5-prior-work) |
| **97.** | [The fifth Busemann–Petty problem in large dimensions and for block symmetries](projects/busemann-petty-section-rigidity/FIFTH.md) | P31a | ⬜ | [✓](review/reports/r459.md#5-prior-work) |
| **97.** | [The sharp Busemann–Petty cone minimax in sufficiently large dimension](projects/busemann-petty-section-rigidity/SIXTH.md) | P31b | ⬜ | [✓](review/reports/r460.md#5-prior-work) |
| **97.** | [The seventh Busemann–Petty minimum in large dimensions and its three-dimensional obstruction](projects/busemann-petty-section-rigidity/SEVENTH.md) | P31c | ⬜ | [✓](review/reports/r461.md#5-prior-work) |
| **97.** | [The eighth Busemann–Petty problem in large dimensions and for block symmetries](projects/busemann-petty-section-rigidity/EIGHTH.md) | P31d | ⬜ | [✓](review/reports/r462.md#5-prior-work) |
| **101.** | [Sharp endpoint Nikolskii inequalities for complex exponential sums](results/analysis-probability-and-optimization/r447-sharp-nikolskii-complex/PROOF.md) | R447 | ⬜ | [✓](review/reports/r447.md#5-prior-work) |
| **102.** | [The endpoint trace inequality for solenoidal charges](results/analysis-probability-and-optimization/r221-solenoidal-endpoint-trace/PROOF.md) | R221 | ⬜ | [✓](review/reports/r221.md#5-prior-work) |
| **103.** | [Excursion counts and spacings in Eulerian circuits on transient tori](projects/eulerian-circuit-excursions/TORI.md) | P30a | ⬜ | [✓](review/reports/r453.md#5-prior-work) |
| **104.** | [Inferring a giant induced spectral gap from Poisson observations](results/analysis-probability-and-optimization/r558-aldous-giant-induced-gap/PROOF.md) | R558 | ⬜ | [✓](review/reports/r558.md#5-prior-work) |
| **105.** | [The critical gradient trace inequality via signed cubical surgery](results/analysis-probability-and-optimization/r226-stolyarov-gradient-trace/PROOF.md) | R226 | ⬜ | [✓](review/reports/r226.md#5-prior-work) |
| **106.** | [The sharp symmetric slicing bound for polar zonoids](results/discrete-geometry-and-tilings/r484-sharp-polar-zonoid/PROOF.md) | R484 | 🖥️ | [✓](review/reports/r484.md#5-prior-work) |
| **107.** | [Sharp flat trace criteria for higher-order elliptic systems](results/analysis-probability-and-optimization/r227-elliptic-flat-traces/PROOF.md) | R227 | ⬜ | [✓](review/reports/r227.md#5-prior-work) |
| **108.** | [Sharp interior-sublattice asymmetry and barycentric constants](results/discrete-geometry-and-tilings/r308-pikhurko-sublattice-asymmetry/PROOF.md) | R308 | 🖥️ | [✓](review/reports/r308.md#5-prior-work) |
| **109.** | [Tenenbaum’s log-divisor discrepancy exponent for every positive power](results/number-theory-and-additive/r232-tenenbaum-log-divisor-discrepancy/PROOF.md) | R232 | ⬜ | [✓](review/reports/r232.md#5-prior-work) |
| **110.** | [Multiplicity one for even-total Newell–Littlewood stretches](results/enumerative-combinatorics/r482-king-even-newell-littlewood/PROOF.md) | R482 | ⬜ | [✓](review/reports/r482.md#5-prior-work) |
| **111.** | [Exact binary denominators and the smallest uniform hypergraphs of positive discrepancy](results/graphs-and-algorithms/r282-uniform-hypergraph-discrepancy/PROOF.md) | R282 | ⚙️ | [✓](review/reports/r282.md#5-prior-work) |
| **112.** | [Identical power moments and opposite stability in three-queue adaptive polling](results/analysis-probability-and-optimization/r233-adaptive-polling-moment-insufficiency/PROOF.md) | R233 | ⬜ | [✓](review/reports/r233.md#5-prior-work) |
| **113.** | [Majority does not maximize the probability of a linear social order](results/analysis-probability-and-optimization/r268-kalai-acyclic/PROOF.md) | R268 | ⚙️ | [✓](review/reports/r268.md#5-prior-work) |
| **114.** | [Sharp flatness for polar zonoids and linear transference for zonoid pairs](results/discrete-geometry-and-tilings/r218-zonoid-flatness-transference/PROOF.md) | R218 | ⬜ | [✓](review/reports/r218.md#5-prior-work) |
| **115.** | [Sharp fractional sphere energy and Möbius stability](results/analysis-probability-and-optimization/r473-fractional-sphere-stability/PROOF.md) | R473 | ⬜ | [✓](review/reports/r473.md#5-prior-work) |
| **116.** | [A direct section-data volume bound at the sharp Sobolev order](projects/busemann-petty-section-rigidity/THIRD.md) | P31e | ⬜ | [✓](review/reports/r463.md#5-prior-work) |
| **117.** | [All-cut floating-body rigidity with orthogonal block symmetries](projects/convex-floating-body-rigidity/BLOCKS.md) | P29b | ⬜ | [✓](review/reports/r450.md#5-prior-work) |
| **118.** | [Sharp symmetric slicing with signed-permutation blocks](results/discrete-geometry-and-tilings/r413-sharp-block-slicing/PROOF.md) | R413 | 🖥️ | [✓](review/reports/r413.md#5-prior-work) |
| **119.** | [Prescribing Ehrhart coefficient fluctuations and face indices together](self-posed/r001-ehrhart-coefficient-fluctuations/PROOF.md) | R001 | ✅ | [✓](review/reports/r001.md#5-prior-work) |
| **120.** | [Sharp continued-fraction criteria for the minimum divisor multiple modulo one](results/number-theory-and-additive/r315-kerner-tenenbaum-criterion/PROOF.md) | R315 | ⬜ | [✓](review/reports/r315.md#5-prior-work) |
| **121.** | [Affine-area limits for lattice polytopes and minimum surface area](results/discrete-geometry-and-tilings/r279-lattice-affine-area/PROOF.md) | R279 | ⬜ | [✓](review/reports/r279.md#5-prior-work) |
| **122.** | [Equality in the cubical edge bound](results/discrete-geometry-and-tilings/r488-cubical-edge-rigidity/EQUALITY.md) | R488 | ⬜ | [✓](review/reports/r488.md#5-prior-work) |
| **123.** | [Sárközy–Sós 7.1 on constant weighted representation counts](projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) | P3a | ✅ | [✓](review/reports/p3a.md#5-prior-work) |
| **124.** | [Joint Smith laws when the last isolated vertex disappears](projects/random-sandpiles-and-smith-laws/p8b-smith-laws.md) | P8b | ⚙️ | [✓](review/reports/r003.md#5-prior-work) |
| **124.** | [Relative asymptotics for both extremes of linear extension counts](projects/linear-extensions-and-order-polytopes/p6b-relative-asymptotics.md) | P6b | ✅ | [✓](review/reports/r018.md#5-prior-work) |
| **126.** | [Kobayashi’s complex Fourier zeros: all planar pairs and two higher-dimensional cases](results/discrete-geometry-and-tilings/r219-kobayashi-complex-fourier-zeros/PROOF.md) | R219 | ⬜ | [✓](review/reports/r219.md#5-prior-work) |
| **127.** | [Generic strictness in the convex Turán problem and the converse for zonotopes](results/discrete-geometry-and-tilings/r205-generic-turan-convex-bodies/PROOF.md) | R205 | ⬜ | [✓](review/reports/r205.md#5-prior-work) |
| **128.** | [The logarithmic correction for the infinite-volume planar FA-1f model](results/analysis-probability-and-optimization/r491-fa1f-planar-log/INFINITE.md) | R491 | ⬜ | [✓](review/reports/r491.md#5-prior-work) |
| **129.** | [Proper minimal relative-multiplicity supports](results/analysis-probability-and-optimization/r489-zygmund-relative-union/NULL.md) | R489 | ⬜ | [✓](review/reports/r489.md#5-prior-work) |
| **129.** | [A counterexample to Pylyavskyy’s conjecture on Kazhdan–Lusztig immanants](results/enumerative-combinatorics/r490-kazhdan-lusztig-two-positive/PROOF.md) | R490 | ⚙️ | [✓](review/reports/r490.md#5-prior-work) |
| **131.** | [Finite constraints for binary simple homogeneous structures](results/posets-and-topology/r477-simple-binary-constraints/PROOF.md) | R477 | ⬜ | [✓](review/reports/r477.md#5-prior-work) |
| **132.** | [Factorial jumps and modular periodicity for arbitrary counting MSO classes](results/enumerative-combinatorics/r213-labelled-count-factorial-jump/PROOF.md) | R213 | ⬜ | [✓](review/reports/r213.md#5-prior-work) |
| **133.** | [Four colours witness failure of monadic NIP](results/posets-and-topology/r312-four-colour-monadic-nip/PROOF.md) | R312 | ⬜ | [✓](review/reports/r312.md#5-prior-work) |
| **134.** | [Small-inradius limits for Poisson hyperplane mosaics](results/analysis-probability-and-optimization/r468-bonnet-small-inradius/PROOF.md) | R468 | ⬜ | [✓](review/reports/r468.md#5-prior-work) |
| **135.** | [Sylvester volume moments: sharp local simplex maximality and the high-moment theorem](results/discrete-geometry-and-tilings/r206-sylvester-volume-moments/PROOF.md) | R206 | ⬜ | [✓](review/reports/r206.md#5-prior-work) |
| **136.** | [Transitive closure intersected with pure Datalog exceeds positive existential transitive closure](results/posets-and-topology/r319-grohe-tc-datalog/PROOF.md) | R319 | ⬜ | [✓](review/reports/r319.md#5-prior-work) |
| **137.** | [Meckes’s random-hull conjecture fails for ordinary simplexes](results/discrete-geometry-and-tilings/r278-meckes-random-hulls/PROOF.md) | R278 | ⬜ | [✓](review/reports/r278.md#5-prior-work) |
| **138.** | [Veech’s problem on vanishing Riemann sums](results/analysis-probability-and-optimization/r286-veech-riemann-sums/PROOF.md) | R286 | ⬜ | [✓](review/reports/r286.md#5-prior-work) |
| **139.** | [Sharp relaxation and mixing for Aldous’s linear-polymer chain](results/analysis-probability-and-optimization/r291-aldous-linear-polymer/PROOF.md) | R291 | ⚙️ | [✓](review/reports/r291.md#5-prior-work) |
| **140.** | [Complete convergence and edge speed for the additive BAB process on the line](results/analysis-probability-and-optimization/r524-additive-bab-convergence/BAB.md) | R524 | ⬜ | [✓](review/reports/r524.md#5-prior-work) |
| **141.** | [An explicit generator core for the Brownian-net point process](results/analysis-probability-and-optimization/r427-brownian-net-generator/PROOF.md) | R427 | ⬜ | [✓](review/reports/r427.md#5-prior-work) |
| **142.** | [Anisotropic Ornstein noninequalities without a parity restriction](results/analysis-probability-and-optimization/r242-ornstein-mixed-parity/PROOF.md) | R242 | ⬜ | [✓](review/reports/r242.md#5-prior-work) |
| **143.** | [Fishburn–Trotter extremizers for linear counts above 2n − 3](projects/linear-extensions-and-order-polytopes/p6c-fishburn-trotter.md) | P6c | ✅ | [✓](review/reports/r019.md#5-prior-work) |
| **144.** | [Three continuous walks contradict Mendonça’s subsequence prediction](projects/monotone-subsequences-of-walks/p5b-continuous-increments.md) | P5b | ✅ | [✓](review/reports/r010.md#5-prior-work) |
| **145.** | [An injective extension of the intersection body operator](results/discrete-geometry-and-tilings/r304-injective-intersection-body-extension/PROOF.md) | R304 | ⬜ | [✓](review/reports/r304.md#5-prior-work) |
| **146.** | [Kuperberg’s polar inner product with all the symmetries of the cube](results/discrete-geometry-and-tilings/r499-kuperberg-1-symmetric/PROOF.md) | R499 | ⬜ | [✓](review/reports/r499.md#5-prior-work) |
| **147.** | [The Sylow 2-subgroup of a random bipartite sandpile group](projects/random-sandpiles-and-smith-laws/p8d-bipartite-groups.md) | P8d | ⚙️ | [✓](review/reports/r092.md#5-prior-work) |
| **147.** | [Endpoint asymptotics for three fractional Brownian arcsine laws](projects/fractional-brownian-persistence-and-conditioning/p4e-arcsine-laws.md) | P4e | ⬜ | [✓](review/reports/r028.md#5-prior-work) |
| **149.** | [Uniform Heun accessory-parameter count](results/analysis-probability-and-optimization/r486-heun-uniform-count/PHASE.md) | R486 | ⬜ | [✓](review/reports/r486.md#5-prior-work) |
| **150.** | [Small Poisson–Voronoi cells: volume, shape and a marked Poisson limit](results/analysis-probability-and-optimization/r472-chenavier-small-voronoi-cells/PROOF.md) | R472 | ⬜ | [✓](review/reports/r472.md#5-prior-work) |
| **151.** | [Near-linear approximation to optimal offline ultrametric distortion](results/graphs-and-algorithms/r434-offline-ultrametric-distortion/PROOF.md) | R434 | ⬜ | [✓](review/reports/r434.md#5-prior-work) |
| **152.** | [Random hulls in fixed polytopes: flag-additive variances and full logarithmic expansions](results/discrete-geometry-and-tilings/r215-random-polytope-flag-expansions/PROOF.md) | R215 | ⬜ | [✓](review/reports/r215.md#5-prior-work) |
| **153.** | [Codimension-three weak Lefschetz through socle degree eight](results/algebra-and-coding/r514-codimension-three-lefschetz/PROOF.md) | R514 | 🖥️ | [✓](review/reports/r514.md#5-prior-work) |
| **154.** | [Eliminating order from globally order-invariant two-variable logic](results/posets-and-topology/r318-order-invariant-fo2/PROOF.md) | R318 | ⬜ | [✓](review/reports/r318.md#5-prior-work) |
| **155.** | [Thomas finiteness for NIP reducts of binary homogeneous structures](results/posets-and-topology/r455-thomas-binary-reducts/PROOF.md) | R455 | ⬜ | [✓](review/reports/r455.md#5-prior-work) |
| **156.** | [Thomas finiteness for monadically NIP structures](projects/monadic-nip-orbits/MONADIC-THOMAS.md) | P25c | ⬜ | [✓](review/reports/r467.md#5-prior-work) |
| **157.** | [Static radial and chordal clustering of percolation spectral samples](results/analysis-probability-and-optimization/r416-percolation-spectral-clustering/PROOF.md) | R416 | ⬜ | [✓](review/reports/r416.md#5-prior-work) |
| **158.** | [The lower tail and continuity of the Hall–Tenenbaum dyadic divisor law](results/number-theory-and-additive/r207-hall-tenenbaum-dyadic-divisor-law/PROOF.md) | R207 | ⬜ | [✓](review/reports/r207.md#5-prior-work) |
| **159.** | [Kátai–Styer finite support for shifted sums of additive functions](results/number-theory-and-additive/r471-katai-styer-finite-support/PROOF.md) | R471 | ⬜ | [✓](review/reports/r471.md#5-prior-work) |
| **160.** | [Rogers’s section theorem for star bodies](results/discrete-geometry-and-tilings/r302-rogers-star-homothety/PROOF.md) | R302 | ⬜ | [✓](review/reports/r302.md#5-prior-work) |
| **161.** | [Finite-temperature Coulomb gases on Jordan curves: a Jack expansion and a trace resonance](results/analysis-probability-and-optimization/r256-coulomb-gas-jordan-curves/PROOF.md) | R256 | ⬜ | [✓](review/reports/r256.md#5-prior-work) |
| **162.** | [Resonant form factors and the half-Sobolev central limit threshold for the circular beta ensemble](self-posed/r257-circular-beta-form-factor/PROOF.md) | R257 | ⬜ | [✓](review/reports/r257.md#5-prior-work) |
| **163.** | [Flat Tesler asymptotics through the transition and arbitrary tall profiles](results/enumerative-combinatorics/r495-tesler-asymptotics/PROOF.md) | R495 | ⬜ | [✓](review/reports/r495.md#5-prior-work) |
| **164.** | [Width and antipodal curvature ratios fail to determine bodies in every dimension above three](results/discrete-geometry-and-tilings/r301-kobayashi-width-ratio/PROOF.md) | R301 | ⬜ | [✓](review/reports/r301.md#5-prior-work) |
| **165.** | [A mixed Poisson law for the closest divisor ratios](self-posed/r309-closest-divisor-ratios/PROOF.md) | R309 | ⬜ | [✓](review/reports/r309.md#5-prior-work) |
| **166.** | [Nonnegative affine mean curvature characterizes maximality in three-space](results/discrete-geometry-and-tilings/r493-affine-mean-curvature-three/PROOF.md) | R493 | ⬜ | [✓](review/reports/r493.md#5-prior-work) |
| **167.** | [Pairing roots and critical points of Weyl and random matrix polynomials](projects/random-polynomial-critical-points/p12a-root-pairing.md) | P12a | ⬜ | [✓](review/reports/r043.md#5-prior-work) |
| **168.** | [Non-Gaussian fluctuations of complex Ginibre critical points](projects/random-polynomial-critical-points/p12b-ginibre-fluctuations.md) | P12b | ⬜ | [✓](review/reports/r044.md#5-prior-work) |
| **169.** | [The minimum expected LCS of two IID permutations](results/enumerative-combinatorics/r200-bukh-zhou-iid-permutation-lcs/PROOF.md) | R200 | ⬜ | [✓](review/reports/r200.md#5-prior-work) |
| **170.** | [Uniform shape and a variance obstruction for patience-sorting piles](results/analysis-probability-and-optimization/r310-central-patience-piles/PROOF.md) | R310 | ⚙️ | [✓](review/reports/r310.md#5-prior-work) |
| **171.** | [The sharp Markov factor for a bounded number of distinct zeros](results/analysis-probability-and-optimization/r497-markov-distinct-zeros/PROOF.md) | R497 | ⬜ | [✓](review/reports/r497.md#5-prior-work) |
| **172.** | [Sharp half-Sobolev reparametrization threshold](results/analysis-probability-and-optimization/r446-lebedev-half-sobolev/PROOF.md) | R446 | ⬜ | [✓](review/reports/r446.md#5-prior-work) |
| **173.** | [Sampled heat kernels: a Polish Feller realization and the trace defect](results/analysis-probability-and-optimization/r260-markov-compactification/PROOF.md) | R260 | ⬜ | [✓](review/reports/r260.md#5-prior-work) |
| **174.** | [Bubble complexity of the Brownian-net backbone](results/analysis-probability-and-optimization/r428-brownian-net-bubbles/PROOF.md) | R428 | ⬜ | [✓](review/reports/r428.md#5-prior-work) |
| **175.** | [A deterministic path factor from the critical beta-splitting tree to the beta coalescent](results/analysis-probability-and-optimization/r289-ctcs-coalescent-factor/PROOF.md) | R289 | ⬜ | [✓](review/reports/r289.md#5-prior-work) |
| **176.** | [The computable growth exponent of Yule–Harding agreement subtrees](results/analysis-probability-and-optimization/r290-yule-harding-agreement-subtrees/PROOF.md) | R290 | 🖥️ | [✓](review/reports/r290.md#5-prior-work) |
| **177.** | [Uniform saturation and monomial complexity for Schur plethysm](results/enumerative-combinatorics/r478-schur-plethysm-snp/PROOF.md) | R478 | ⬜ | [✓](review/reports/r478.md#5-prior-work) |
| **178.** | [Unimodality of type-two pure O-sequences and the sharp type threshold](results/algebra-and-coding/r229-pure-o-type-two/PROOF.md) | R229 | ⚙️ | [✓](review/reports/r229.md#5-prior-work) |
| **179.** | [The survival exponent for avoiding a high-dimensional orthant](projects/brownian-ranks-and-first-passage/p10d-orthant-hitting.md) | P10d | ⬜ | [✓](review/reports/r017.md#5-prior-work) |
| **179.** | [A fractional Brownian meander for discrete and continuous barriers](projects/fractional-brownian-persistence-and-conditioning/p4c-meander.md) | P4c | ⬜ | [✓](review/reports/r026.md#5-prior-work) |
| **181.** | [A sharp projection-body lower bound for the leading Schneider–Janson coefficient](results/discrete-geometry-and-tilings/r498-schneider-janson-leading/PROOF.md) | R498 | ⬜ | [✓](review/reports/r498.md#5-prior-work) |
| **182.** | [Nonconvex random coverage requires translated tangent cones](results/analysis-probability-and-optimization/r292-penrose-nonconvex-coverage/PROOF.md) | R292 | ⬜ | [✓](review/reports/r292.md#5-prior-work) |
| **183.** | [An incidence-treewidth dichotomy for counting permutation patterns](self-posed/r220-counting-permutation-patterns-treewidth/PROOF.md) | R220 | ⬜ | [✓](review/reports/r220.md#5-prior-work) |
| **184.** | [A growth gap and unlabelled antichains in homogeneous binary structures](results/posets-and-topology/r211-homogeneous-binary-growth-antichains/PROOF.md) | R211 | ⬜ | [✓](review/reports/r211.md#5-prior-work) |
| **185.** | [Well-quasi-ordered graph ages with superexponential profiles and nearly linear clique-width](projects/wqo-graph-ages/profiles/PROOF.md) | P21a | ⬜ | [✓](review/reports/r245.md#5-prior-work) |
| **186.** | [Two-factor continuous Fourier representations and the Wiener obstruction](results/analysis-probability-and-optimization/r457-lebedev-u-products/PROOF.md) | R457 | ⬜ | [✓](review/reports/r457.md#5-prior-work) |
| **187.** | [Baran’s pointwise Bernstein problem and the gradient-volume identity](results/analysis-probability-and-optimization/r259-baran-bernstein/PROOF.md) | R259 | ⬜ | [✓](review/reports/r259.md#5-prior-work) |
| **188.** | [Uniform boundedness on interpolating Blaschke products](results/analysis-probability-and-optimization/r263-blaschke-uniform-boundedness/PROOF.md) | R263 | ⬜ | [✓](review/reports/r263.md#5-prior-work) |
| **189.** | [A negative answer to Weingartner’s small-sieve Question 2](results/number-theory-and-additive/r480-weingartner-small-sieve/PROOF.md) | R480 | ⬜ | [✓](review/reports/r480.md#5-prior-work) |
| **190.** | [Jonasson’s strong difference-body inclusion fails in each dimension at least three](results/discrete-geometry-and-tilings/r494-jonasson-difference-body/PROOF.md) | R494 | ⬜ | [✓](review/reports/r494.md#5-prior-work) |
| **191.** | [Extensive root-majorization operators and their finite-degree orbits](results/analysis-probability-and-optimization/r476-borcea-extensive-operators/PROOF.md) | R476 | ⬜ | [✓](review/reports/r476.md#5-prior-work) |
| **192.** | [Counting integers with a fixed number of divisors in long intervals](projects/divisors-in-intervals/p11b-long-intervals.md) | P11b | ⬜ | [✓](review/reports/r029.md#5-prior-work) |
| **193.** | [A subsequence limit law for recursive separable permutations](projects/monotone-subsequences-of-walks/p5g-separable-permutations.md) | P5g | ⬜ | [✓](review/reports/r013.md#5-prior-work) |
| **193.** | [Zero-count variance of order n² log n in the equal-degree Li–Wei model](results/analysis-probability-and-optimization/r037-zeros-of-random-harmonic-polynomials/PROOF.md) | R037 | ⬜ | [✓](review/reports/r037.md#5-prior-work) |
| **195.** | [Sharp cyclicity with a strict growth margin for irregular radial weights](results/analysis-probability-and-optimization/r481-beurling-radial-cyclicity/PROOF.md) | R481 | ⬜ | [✓](review/reports/r481.md#5-prior-work) |
| **196.** | [The Protasov–Jungers Euler step without a real-spectrum restriction](results/analysis-probability-and-optimization/r492-protasov-jungers-step/PROOF.md) | R492 | ⬜ | [✓](review/reports/r492.md#5-prior-work) |
| **197.** | [Optimal linear Cayley codimension and the width-one threshold](results/discrete-geometry-and-tilings/r202-linear-cayley-codimension/PROOF.md) | R202 | ⬜ | [✓](review/reports/r202.md#5-prior-work) |
| **198.** | [Sharp projection inequalities with two excess generators](results/discrete-geometry-and-tilings/r496-brannen-two-excess/PROOF.md) | R496 | ⬜ | [✓](review/reports/r496.md#5-prior-work) |
| **199.** | [The stretch–length exponent for Steiner networks is 3/4](projects/geometric-network-efficiency/stretch-length/PROOF.md) | P22a | ⬜ | [✓](review/reports/r247.md#5-prior-work) |
| **200.** | [How many edge additions decorrelate a random sandpile group?](projects/random-sandpiles-and-smith-laws/p8c-edge-additions.md) | P8c | ⚙️ | [✓](review/reports/r004.md#5-prior-work) |
| **200.** | [Inversions of diffusing particles violate the predicted scaling law](projects/brownian-ranks-and-first-passage/p10g-inversions.md) | P10g | ⬜ | [✓](review/reports/r021.md#5-prior-work) |
| **202.** | [A larger lower bound for gaps between sums of two squares](partials/r078-gaps-between-sums-of-two-squares/PROOF.md) | R078 | ⚙️ | [✓](review/reports/r078.md#5-prior-work) |
| **203.** | [Unlabelled induced-subgraph well-quasi-ordering implies monadic dependence](results/graphs-and-algorithms/r208-unlabelled-wqo-monadic-dependence/PROOF.md) | R208 | ⬜ | [✓](review/reports/r208.md#5-prior-work) |
| **204.** | [A well-quasi-ordered graph age containing Rado’s order](projects/wqo-graph-ages/rado/PROOF.md) | P21b | ⬜ | [✓](review/reports/r246.md#5-prior-work) |
| **205.** | [Fractional Brownian excursions and the density near an absorbing wall](projects/fractional-brownian-persistence-and-conditioning/p4d-excursions.md) | P4d | ⬜ | [✓](review/reports/r027.md#5-prior-work) |
| **206.** | [The sharp loss in Montgomery’s weighted power-sum problem](results/analysis-probability-and-optimization/r287-montgomery-weighted-power-sums/PROOF.md) | R287 | ⬜ | [✓](review/reports/r287.md#5-prior-work) |
| **207.** | [Sharp critical rates for the restless-bandit LP gap](self-posed/r281-restless-bandit-jordan/PROOF.md) | R281 | ⬜ | [✓](review/reports/r281.md#5-prior-work) |
| **208.** | [Cubical g-nonnegativity for cube-subcomplex homology spheres](results/discrete-geometry-and-tilings/r474-cubical-g-vector-embedded/PROOF.md) | R474 | ⬜ | [✓](review/reports/r474.md#5-prior-work) |
| **209.** | [Shortest and longest root excursions in Eulerian circuits on the cube](projects/eulerian-circuit-excursions/CUBE.md) | P30b | ⬜ | [✓](review/reports/r425.md#5-prior-work) |
| **210.** | [The Brownian sheet constant in strong Bruhat comparability](results/enumerative-combinatorics/r034-strong-bruhat-comparability/PROOF.md) | R034 | ⬜ | [✓](review/reports/r034.md#5-prior-work) |
| **211.** | [Sharp asymptotics for the number of distinct period sets of words](results/enumerative-combinatorics/r106-period-sets-of-words/PROOF.md) | R106 | ⚙️ | [✓](review/reports/r106.md#5-prior-work) |
| **212.** | [Generic failure of positive Crofton measures for Busemann hypersurface area](results/discrete-geometry-and-tilings/r204-generic-crofton/PROOF.md) | R204 | ⬜ | [✓](review/reports/r204.md#5-prior-work) |
| **213.** | [Exact Busemann–Hausdorff area contraction onto most planes of fixed codimension](results/discrete-geometry-and-tilings/r515-busemann-petty-tenth-random/RANDOM.md) | R515 | ⬜ | [✓](review/reports/r515.md#5-prior-work) |
| **214.** | [Increasing subsequence growth in the Pemantle–Peres walk](projects/monotone-subsequences-of-walks/p5f-ultra-fat-tails.md) | P5f | 🖥️ | [✓](review/reports/r056.md#5-prior-work) |
| **214.** | [The first reversal of Brownian particle order in large populations](projects/brownian-ranks-and-first-passage/p10h-reversal.md) | P10h | ⬜ | [✓](review/reports/r022.md#5-prior-work) |
| **216.** | [The first transitions in the Erdős–Rothschild booksize problem](projects/extremal-booksize/p7b-transitions.md) | P7b | ⬜ | [✓](review/reports/r030.md#5-prior-work) |
| **217.** | [Digit products with nonzero prime mean](results/number-theory-and-additive/r516-katai-digit-prime-means/PROOF.md) | R516 | ⬜ | [✓](review/reports/r516.md#5-prior-work) |
| **217.** | [Hermite constructions for Turán’s coefficient-controlled strip questions](results/analysis-probability-and-optimization/r517-turan-hermite-strip/PROOF.md) | R517 | ⬜ | [✓](review/reports/r517.md#5-prior-work) |
| **219.** | [Deterministic cycles and waiting-time limits for renewal polling with large switch-overs](projects/cyclic-polling-laws/renewal-large-switchovers/PROOF.md) | P20b | ⬜ | [✓](review/reports/r235.md#5-prior-work) |
| **220.** | [No residual deficiencies in the near-maximal Edrei–Fuchs regime](results/analysis-probability-and-optimization/r528-edrei-fuchs-residual/PROOF.md) | R528 | ⬜ | [✓](review/reports/r528.md#5-prior-work) |
| **221.** | [The Palm lineage tree of low-density branching and coalescing particles](results/analysis-probability-and-optimization/r454-cbrw-palm-lineages/PROOF.md) | R454 | ⬜ | [✓](review/reports/r454.md#5-prior-work) |
| | <a name="t4-flagships"></a>**Tier 4. Flagships** (132) | | | |
| **222.** | [Kuperberg’s filled join: Hanner rigidity and the planar maximum](results/discrete-geometry-and-tilings/r238-kuperberg-filled-join/PROOF.md) | R238 | ⬜ | [✓](review/reports/r238.md#5-prior-work) |
| **223.** | [Sorting can erase a large stable Kronecker multiplicity](results/enumerative-combinatorics/r512-gui-kronecker-sorting/PROOF.md) | R512 | ⬜ | [✓](review/reports/r512.md#5-prior-work) |
| **224.** | [Linear tests and sharp intrinsic distortion for the Dubiner distance](results/analysis-probability-and-optimization/r258-dubiner-intrinsic-gap/PROOF.md) | R258 | ⬜ | [✓](review/reports/r258.md#5-prior-work) |
| **225.** | [A single Steiner symmetrization can enlarge polar volume in every direction](results/discrete-geometry-and-tilings/r276-steiner-polar-volume/PROOF.md) | R276 | ⬜ | [✓](review/reports/r276.md#5-prior-work) |
| **226.** | [Lewis’s ray accessibility fails for Green superlevels](results/analysis-probability-and-optimization/r429-lewis-linear-accessibility/PROOF.md) | R429 | ⬜ | [✓](review/reports/r429.md#5-prior-work) |
| **227.** | [Simultaneous endpoint Fourier decay under a common homeomorphism](results/analysis-probability-and-optimization/r458-lebedev-endpoint-decay/PROOF.md) | R458 | ⬜ | [✓](review/reports/r458.md#5-prior-work) |
| **228.** | [Better-quasi-ordering of countable completions](projects/named-points-countable-completions/pouzet-countable-completion/PROOF.md) | P24b | ⬜ | [✓](review/reports/r284.md#5-prior-work) |
| **229.** | [Minimum hereditary speeds and the window above the restricted Bell bound](results/posets-and-topology/r303-restricted-bell-hereditary-speeds/PROOF.md) | R303 | ⬜ | [✓](review/reports/r303.md#5-prior-work) |
| **230.** | [Sharp Wills coefficients and Ehrhart’s enclosing-box bound](results/discrete-geometry-and-tilings/r203-sharp-wills-coefficients/PROOF.md) | R203 | ⬜ | [✓](review/reports/r203.md#5-prior-work) |
| **231.** | [Two exact finite-sample tests for topological stability of Fourier spaces](results/analysis-probability-and-optimization/r479-topological-stability-samples/PROOF.md) | R479 | ⬜ | [✓](review/reports/r479.md#5-prior-work) |
| **232.** | [Multiple unbounded major-road components in a scale-invariant random spatial network](results/analysis-probability-and-optimization/r313-aldous-sirsn-major-roads/PROOF.md) | R313 | ⬜ | [✓](review/reports/r313.md#5-prior-work) |
| **233.** | [A compact-group counterexample to the Kátai–Subbarao conjecture](results/number-theory-and-additive/r521-katai-subbarao-torus/PROOF.md) | R521 | ⬜ | [✓](review/reports/r521.md#5-prior-work) |
| **234.** | [Affine-surface-area covariance and higher differences of expected face counts](results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/PROOF.md) | R285 | ⬜ | [✓](review/reports/r285.md#5-prior-work) |
| **235.** | [The optimal memoryless rule in Robbins’ expected-rank problem](partials/r311-robbins-optimal-memoryless/PROOF.md) | R311 | 🖥️ | [✓](review/reports/r311.md#5-prior-work) |
| **236.** | [Hall–Tenenbaum’s fixed-interval exponent for the complex divisor function](results/number-theory-and-additive/r197-complex-divisor-exponent/PROOF.md) | R197 | ⬜ | [✓](review/reports/r197.md#5-prior-work) |
| **237.** | [Ball comparisons fail for the Busemann–Petty hypersection minimum in dimensions five and six](results/discrete-geometry-and-tilings/r525-busemann-petty-fourth-ball/BALL.md) | R525 | ⬜ | [✓](review/reports/r525.md#5-prior-work) |
| **237.** | [Relative recurrence rigidity for multiplicative functions](results/number-theory-and-additive/r527-relative-recurrence/PROOF.md) | R527 | ⬜ | [✓](review/reports/r527.md#5-prior-work) |
| **239.** | [Korevaar’s square problem and optimal Fekete arc discrepancy](results/analysis-probability-and-optimization/r198-korevaar-fekete-discrepancy/PROOF.md) | R198 | ⬜ | [✓](review/reports/r198.md#5-prior-work) |
| **240.** | [Positive circuits from sign discrepancy: the Nill–Padrol conjecture](results/discrete-geometry-and-tilings/r237-nill-padrol-positive-circuits/PROOF.md) | R237 | ⬜ | [✓](review/reports/r237.md#5-prior-work) |
| **241.** | [Shadow-system rigidity without primal-volume affinity](results/discrete-geometry-and-tilings/r277-shadow-system-rigidity/PROOF.md) | R277 | ⬜ | [✓](review/reports/r277.md#5-prior-work) |
| **242.** | [Homothetic returns of intersection bodies with small relative displacement](partials/r306-homothetic-intersection-body-returns/PROOF.md) | R306 | ⬜ | [✓](review/reports/r306.md#5-prior-work) |
| **243.** | [Two named elements suffice for finite binary signatures](projects/named-points-countable-completions/pouzet-two-named-vertices/BINARY.md) | P24a | ⬜ | [✓](review/reports/r295.md#5-prior-work) |
| **244.** | [A deterministic success-bit protocol for every arrival rate below 1/e](results/analysis-probability-and-optimization/r307-aloha-success-bit/PROOF.md) | R307 | ⬜ | [✓](review/reports/r307.md#5-prior-work) |
| **245.** | [Primitive injective-tuple orbit sequences are not closed under products](results/posets-and-topology/r505-cameron-primitive-product/PROOF.md) | R505 | 🖥️ | [✓](review/reports/r505.md#5-prior-work) |
| **246.** | [A near-linear determinant bound for Graver elements](self-posed/r265-graver-determinant-bound/PROOF.md) | R265 | ⬜ | [✓](review/reports/r265.md#5-prior-work) |
| **247.** | [Linear-growth multisets and the exact perturbation threshold for polynomial sequences](results/number-theory-and-additive/r250-folkman-burr-subcompleteness/PROOF.md) | R250 | ⬜ | [✓](review/reports/r250.md#5-prior-work) |
| **248.** | [The normal order and limiting law of coprime consecutive divisors](results/number-theory-and-additive/r297-coprime-consecutive-divisor-law/PROOF.md) | R297 | ⬜ | [✓](review/reports/r297.md#5-prior-work) |
| **249.** | [Sharp Ehrhart coefficient bounds for lattice zonotopes](results/discrete-geometry-and-tilings/r283-sharp-zonotope-ehrhart/PROOF.md) | R283 | ⬜ | [✓](review/reports/r283.md#5-prior-work) |
| **250.** | [The fixed-ratio percolation-animal saddle prefactor fails](results/analysis-probability-and-optimization/r529-percolation-fixed-ratio/FIXED-RATIO.md) | R529 | ⬜ | [✓](review/reports/r529.md#5-prior-work) |
| **251.** | [Transcendental algebroid solutions of Hayman’s second-order equation](results/analysis-probability-and-optimization/r518-hayman-algebroid/PROOF.md) | R518 | ⬜ | [✓](review/reports/r518.md#5-prior-work) |
| **252.** | [A degree-sequence hole for simple hypergraphs in dimension ten](results/graphs-and-algorithms/r513-hypergraph-degree-sequence-ten/PROOF.md) | R513 | ⬜ | [✓](review/reports/r513.md#5-prior-work) |
| **253.** | [Connected graph determinants and small adjacency eigenvalues](results/algebra-and-coding/r231-connected-graph-determinant-and-small-eigenvalues/PROOF.md) | R231 | ⚙️ | [✓](review/reports/r231.md#5-prior-work) |
| **254.** | [Geometric floors: almost-everywhere strong completeness below 1.543689…](partials/r228-geometric-floors/PROOF.md) | R228 | 🖥️ | [✓](review/reports/r228.md#5-prior-work) |
| **255.** | [Faster merger rates can prevent percolation in the square-grid empire process](results/analysis-probability-and-optimization/r519-empire-rate-nonmonotonicity/PROOF.md) | R519 | ⬜ | [✓](review/reports/r519.md#5-prior-work) |
| **256.** | [The sharp order of forced tripartite subgraphs in dense coprime graphs](results/number-theory-and-additive/r271-coprime-tripartite-size/PROOF.md) | R271 | ⬜ | [✓](review/reports/r271.md#5-prior-work) |
| **257.** | [Polynomial threshold weights: leading logarithms and degree increases](results/algebra-and-coding/r314-polynomial-threshold-weights/PROOF.md) | R314 | ⚙️ | [✓](review/reports/r314.md#5-prior-work) |
| **258.** | [Sharp logarithmic volume growth at fixed Ehrhart degree](self-posed/r293-ehrhart-degree-volume/PROOF.md) | R293 | ⬜ | [✓](review/reports/r293.md#5-prior-work) |
| **259.** | [Almost-Lipschitz continuity and relaxation for jets of mixed smoothness](results/analysis-probability-and-optimization/r305-mixed-jet-regularity/PROOF.md) | R305 | ⬜ | [✓](review/reports/r305.md#5-prior-work) |
| **260.** | [One-point rigidity for smooth interval-filling greedy expansions](results/number-theory-and-additive/r526-katai-greedy-rigidity/PROOF.md) | R526 | ⬜ | [✓](review/reports/r526.md#5-prior-work) |
| **261.** | [Superlogarithmically many disjoint representations without a minimal subbasis](results/number-theory-and-additive/r296-erdos-nathanson-disjoint-representations/PROOF.md) | R296 | ⬜ | [✓](review/reports/r296.md#5-prior-work) |
| **262.** | [Exact multiplicities of divisors in fixed-ratio intervals](projects/divisors-in-intervals/p11d-fixed-ratio.md) | P11d | ⬜ | [✓](review/reports/r214.md#5-prior-work) |
| **263.** | [Prime-group colorful partition theorem](projects/colorful-convex-partitions/02-prime-groups.md) | P1a | 🟡 | [✓](review/reports/p1a.md#5-prior-work) |
| **264.** | [Simultaneous divergence after every nonrotational disk automorphism](results/analysis-probability-and-optimization/r536-universal-equivalent-series/PROOF.md) | R536 | ⬜ | [✓](review/reports/r536.md#5-prior-work) |
| **265.** | [An entropy formula linking minimum booksize to induced matchings](projects/extremal-booksize/p7c-entropy.md) | P7c | ⚙️ | [✓](review/reports/r032.md#5-prior-work) |
| **265.** | [Square-root growth just above the Erdős book threshold](projects/extremal-booksize/p7d-square-root-law.md) | P7d | 🖥️ | [✓](review/reports/r054.md#5-prior-work) |
| **267.** | [A degree bound for invariant degenerate Herman rings](results/analysis-probability-and-optimization/r500-bergweiler-herman-rings/PROOF.md) | R500 | ⬜ | [✓](review/reports/r500.md#5-prior-work) |
| **268.** | [Power-free prefix return frequencies and sharp uniform tuple length](results/number-theory-and-additive/r298-power-free-prefix-returns/PROOF.md) | R298 | ⬜ | [✓](review/reports/r298.md#5-prior-work) |
| **269.** | [The residue law for perfect matching counts in random hypergraphs](projects/random-matching-counts-modulo-integers/p14a-matching-residues.md) | P14a | ⚙️ | [✓](review/reports/r047.md#5-prior-work) |
| **270.** | [Rigidity for multiplicative functions on two floor sequences](results/number-theory-and-additive/r532-katai-phong-floor-rigidity/PROOF.md) | R532 | ⬜ | [✓](review/reports/r532.md#5-prior-work) |
| **270.** | [Simultaneous divergence of Fourier degree sums at the critical Hölder exponent](results/analysis-probability-and-optimization/r540-brezis-critical-divergence/PROOF.md) | R540 | ⬜ | [✓](review/reports/r540.md#5-prior-work) |
| **272.** | [The permanent of a random bipartite graph is uniform modulo 3](results/algebra-and-coding/wave-10-3-random-bipartite-permanent-mod-3/PROOF.md) | W10.3 | ✅ | [✓](review/reports/wave-10-3.md#5-prior-work) |
| **273.** | [Balanced repetitions minimize the sum of absolute inner products](results/analysis-probability-and-optimization/r045-balanced-repetitions-and-frame-energies/PROOF.md) | R045 | ⬜ | [✓](review/reports/r045.md#5-prior-work) |
| **274.** | [Fixed-dimensional Davenport limits and eventual simplex support for Euclidean balls](results/number-theory-and-additive/r225-spatial-davenport/PROOF.md) | R225 | ⬜ | [✓](review/reports/r225.md#5-prior-work) |
| **275.** | [Affine motion lattices and two-sided unit moves for triangular hives](results/enumerative-combinatorics/r520-hive-motion-lattices/PROOF.md) | R520 | ⬜ | [✓](review/reports/r520.md#5-prior-work) |
| **276.** | [The involution-square sequence is not an injective-tuple orbit sequence](results/posets-and-topology/r504-cameron-involution-orbits/PROOF.md) | R504 | ⬜ | [✓](review/reports/r504.md#5-prior-work) |
| **277.** | [A Weil–Petersson quasicircle with unbounded normalized Fekete discriminants](results/analysis-probability-and-optimization/r255-fekete-discriminant/PROOF.md) | R255 | ⬜ | [✓](review/reports/r255.md#5-prior-work) |
| **278.** | [Prescribing the normality locus of successive derivatives](results/analysis-probability-and-optimization/r288-rubel-maclane-locus/PROOF.md) | R288 | ⬜ | [✓](review/reports/r288.md#5-prior-work) |
| **279.** | [Pach–Tardos cross-intersection extremizers for large alphabets](partials/r061-pach-tardos-cross-intersecting-vectors/PROOF.md) | R061 | ⚙️ | [✓](review/reports/r061.md#5-prior-work) |
| **280.** | [Character separation versus positive-definite separation](results/analysis-probability-and-optimization/r216-positive-definite-separation/PROOF.md) | R216 | ⬜ | [✓](review/reports/r216.md#5-prior-work) |
| **281.** | [A nonsymmetric many-body Santaló inequality from spacelike graphs](self-posed/r317-spacelike-many-body/PROOF.md) | R317 | ⬜ | [✓](review/reports/r317.md#5-prior-work) |
| **282.** | [Uniform cycle asymptotics over all nontrivial descent sets](results/enumerative-combinatorics/wave-50-8-elizalde-troyka-uniform-cycle-descents/PROOF.md) | W50.8 | ✅ | [✓](review/reports/wave-50-8.md#5-prior-work) |
| **282.** | [The 213-to-123 rewrite on Young-diagram transversals is confluent](results/enumerative-combinatorics/wave-41-4-stankova-213-123-confluence/PROOF.md) | W41.4 | ✅ | [✓](review/reports/wave-41-4.md#5-prior-work) |
| **284.** | [Non-elliptic strict self-maximizers for affine surface area](results/discrete-geometry-and-tilings/r535-barany-elliptic-type/PROOF.md) | R535 | ⬜ | [✓](review/reports/r535.md#5-prior-work) |
| **285.** | [Higher integration lowers the Brownian persistence exponent](projects/fractional-brownian-persistence-and-conditioning/p4h-persistence-gaps.md) | P4h | ⬜ | [✓](review/reports/r063.md#5-prior-work) |
| **285.** | [The time of the maximum of a fractional Brownian bridge](projects/fractional-brownian-persistence-and-conditioning/p4g-bridge-maximum.md) | P4g | ⬜ | [✓](review/reports/r060.md#5-prior-work) |
| **285.** | [Two-sided survival for fractional Brownian motion and its integral](projects/fractional-brownian-persistence-and-conditioning/p4f-two-sided-survival.md) | P4f | ⬜ | [✓](review/reports/r059.md#5-prior-work) |
| **288.** | [Single crossings of almost affine subharmonic functions](results/analysis-probability-and-optimization/r534-eremenko-single-crossing/PROOF.md) | R534 | ⬜ | [✓](review/reports/r534.md#5-prior-work) |
| **289.** | [Bojanov’s Chebyshev-cell derivative extremum fails for fixed p>2](results/analysis-probability-and-optimization/r522-bojanov-chebyshev-cell/PROOF.md) | R522 | ⬜ | [✓](review/reports/r522.md#5-prior-work) |
| **290.** | [Speyer’s quadratic coefficient in every rank](projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md) | P2a | ✅ | [✓](review/reports/p2a.md#5-prior-work) |
| **291.** | [The packing-minima transference conjecture fails at every interior index](results/discrete-geometry-and-tilings/r217-packing-minima-transference/PROOF.md) | R217 | ⬜ | [✓](review/reports/r217.md#5-prior-work) |
| **292.** | [Sharp Busemann–Petty hypersection minima in signed symmetry classes](results/discrete-geometry-and-tilings/r531-busemann-petty-fourth-signed/PROOF.md) | R531 | ⬜ | [✓](review/reports/r531.md#5-prior-work) |
| **293.** | [Equality cases and stability in Edwards’ book bound](projects/extremal-booksize/p7f-edwards-stability.md) | P7f | ⚙️ | [✓](review/reports/r079.md#5-prior-work) |
| **294.** | [The stationary heavy-traffic law of a fully saturated input-queued switch](projects/input-queued-switches/stationary-heavy-traffic/PROOF.md) | P18b | ⬜ | [✓](review/reports/r230.md#5-prior-work) |
| **295.** | [Linear-extension coincidences, Stanley equality and three-polytope Alexandrov–Fenchel equality](results/posets-and-topology/r252-linear-extension-coincidences/PROOF.md) | R252 | ⚙️ | [✓](review/reports/r252.md#5-prior-work) |
| **296.** | [The Stanley depth of the edge ideal of every complete graph](results/algebra-and-coding/r269-stanley-depth-two/PROOF.md) | R269 | ⚙️ | [✓](review/reports/r269.md#5-prior-work) |
| **297.** | [A sharp square-root counterexample to the conjectured near-L¹ blow-up for differential inequalities](results/analysis-probability-and-optimization/r243-ornstein-sharp-p/PROOF.md) | R243 | ⬜ | [✓](review/reports/r243.md#5-prior-work) |
| **298.** | [The exact degree-wise relaxation envelope for Metropolis at a geometric time](results/analysis-probability-and-optimization/r261-aldous-cayley-metropolis/PROOF.md) | R261 | ⬜ | [✓](review/reports/r261.md#5-prior-work) |
| **299.** | [Diamond zero restrictions: sharp joint Markov factors and the critical angle](results/analysis-probability-and-optimization/r523-diamond-joint-markov/PROOF.md) | R523 | ⬜ | [✓](review/reports/r523.md#5-prior-work) |
| **300.** | [Which prescribed angles occur in spherical polygons?](results/discrete-geometry-and-tilings/r451-spherical-polygon-angles/PROOF.md) | R451 | ⬜ | [✓](review/reports/r451.md#5-prior-work) |
| **300.** | [A star subbody with the ball’s central-section perimeters](results/discrete-geometry-and-tilings/r452-gardner-star-perimeters-lipschitz/PROOF.md) | R452 | ⬜ | [✓](review/reports/r452.md#5-prior-work) |
| **302.** | [Joint queue-length transforms for gated and one-limited polling](projects/cyclic-polling-laws/gated-one-limited/PROOF.md) | P20a | ⬜ | [✓](review/reports/r234.md#5-prior-work) |
| **303.** | [The route-efficiency frontier and Poisson β-skeletons](projects/geometric-network-efficiency/route-efficiency/PROOF.md) | P22c | ⬜ | [✓](review/reports/r249.md#5-prior-work) |
| **304.** | [Heavy-traffic fluctuations of fixed-choice supermarket queues](results/analysis-probability-and-optimization/r040-fixed-choice-supermarket-queues/PROOF.md) | R040 | ⬜ | [✓](review/reports/r040.md#5-prior-work) |
| **304.** | [Poisson extremes on the inner boundary of a planar random walk](results/analysis-probability-and-optimization/r035-extreme-visits-on-the-range-boundary/PROOF.md) | R035 | ⬜ | [✓](review/reports/r035.md#5-prior-work) |
| **306.** | [Jumps in minimum booksize above higher Turán thresholds](projects/extremal-booksize/p7e-turan-thresholds.md) | P7e | ⬜ | [✓](review/reports/r057.md#5-prior-work) |
| **306.** | [Exact uniform cutset thresholds in truncated Boolean lattices](results/posets-and-topology/r041-boolean-cutset-thresholds/PROOF.md) | R041 | ⬜ | [✓](review/reports/r041.md#5-prior-work) |
| **308.** | [Refined modal asymptotics for the kth divisor](results/number-theory-and-additive/r511-erdos-modal-divisor/PROOF.md) | R511 | ⬜ | [✓](review/reports/r511.md#5-prior-work) |
| **309.** | [Sharp weight of Euclidean grid spanners](projects/geometric-network-efficiency/grid-spanners/PROOF.md) | P22b | ⬜ | [✓](review/reports/r248.md#5-prior-work) |
| **310.** | [Six coplanar points on smooth manifolds in dimension five](projects/coplanarity-on-smooth-manifolds/p13a-six-points.md) | P13a | ⚙️ | [✓](review/reports/r139.md#5-prior-work) |
| **311.** | [Transcendence of the limiting probability of an unbordered word](results/enumerative-combinatorics/wave-44-5-unbordered-word-limit-transcendence/PROOF.md) | W44.5 | ✅ | [✓](review/reports/wave-44-5.md#5-prior-work) |
| **312.** | [Spread-free deterministic line embeddings for arbitrary finite metrics](results/graphs-and-algorithms/r440-spread-free-line-distortion/PROOF.md) | R440 | ⬜ | [✓](review/reports/r440.md#5-prior-work) |
| **313.** | [Gaussian mixtures for Hamming weights in different affine bases](partials/r038-hamming-weights-in-arbitrary-affine-bases/PROOF.md) | R038 | ⬜ | [✓](review/reports/r038.md#5-prior-work) |
| **313.** | [Counting divisors in the complementary range of Ford’s problem](projects/divisors-in-intervals/p11c-complementary-range.md) | P11c | ⬜ | [✓](review/reports/r062.md#5-prior-work) |
| **315.** | [Exact coincidences of two multiplicative functions](results/number-theory-and-additive/r530-multiplicative-exact-coincidences/PROOF.md) | R530 | ⬜ | [✓](review/reports/r530.md#5-prior-work) |
| **316.** | [A finiteness criterion for rank losses in the secretary problem](results/analysis-probability-and-optimization/r077-finiteness-in-rank-dependent-optimal-stopping/PROOF.md) | R077 | ⬜ | [✓](review/reports/r077.md#5-prior-work) |
| **316.** | [Exact quantitative lattice Helly numbers for 2 ≤ k ≤ d + 1](projects/quantitative-helly-numbers/p9b-exact-small-counts.md) | P9b | ⬜ | [✓](review/reports/r050.md#5-prior-work) |
| **318.** | [Typical star discrepancy of random digital nets over prime fields](projects/discrepancy-of-digital-and-hybrid-sequences/p15a-random-digital-nets.md) | P15a | ⬜ | [✓](review/reports/r053.md#5-prior-work) |
| **319.** | [Exit probabilities for fractional Brownian motion near a boundary](projects/fractional-brownian-persistence-and-conditioning/p4i-exit-probabilities.md) | P4i | ⬜ | [✓](review/reports/r084.md#5-prior-work) |
| **319.** | [Lundberg’s conjectures on random perturbations of a planar center](results/analysis-probability-and-optimization/r068-random-perturbations-of-a-planar-center/PROOF.md) | R068 | ⬜ | [✓](review/reports/r068.md#5-prior-work) |
| **321.** | [Sharp size bounds for sparse relative expanders over prime fields](partials/r064-sparse-relative-expanders/PROOF.md) | R064 | ⬜ | [✓](review/reports/r064.md#5-prior-work) |
| **321.** | [Typical linear extension counts of random multidimensional orders](projects/linear-extensions-and-order-polytopes/p6f-random-orders.md) | P6f | ⬜ | [✓](review/reports/r107.md#5-prior-work) |
| **323.** | [Kurylenko’s conjectures on thin lattice simplices](results/discrete-geometry-and-tilings/r316-kurylenko-thin-simplices/PROOF.md) | R316 | ⬜ | [✓](review/reports/r316.md#5-prior-work) |
| **324.** | [Prime-power factor words: limit laws, centering, and central-fiber nonuniformity](results/number-theory-and-additive/r537-katai-prime-factor-words/PROOF.md) | R537 | ⬜ | [✓](review/reports/r537.md#5-prior-work) |
| **324.** | [An infinite admissible obstruction to Erdős’s squarefree shift property](results/number-theory-and-additive/r542-erdos-squarefree-property-q/PROOF.md) | R542 | ⬜ | [✓](review/reports/r542.md#5-prior-work) |
| **326.** | [Singhal’s sandpile conjecture for three or more equal parts](projects/random-sandpiles-and-smith-laws/p8e-multipartite-groups.md) | P8e | ⬜ | [✓](review/reports/r143.md#5-prior-work) |
| **327.** | [Oscillating exponents for increasing subsequences of random walks](projects/monotone-subsequences-of-walks/p5c-oscillating-exponents.md) | P5c | ⬜ | [✓](review/reports/r098.md#5-prior-work) |
| **328.** | [A Poisson law for missing primes of central binomial coefficients](results/number-theory-and-additive/r046-missing-primes-of-central-binomial-coefficients/PROOF.md) | R046 | ⬜ | [✓](review/reports/r046.md#5-prior-work) |
| **329.** | [Brownian occupation times in a high-dimensional orthant](projects/brownian-ranks-and-first-passage/p10e-occupation-times.md) | P10e | ⬜ | [✓](review/reports/r058.md#5-prior-work) |
| **329.** | [Minimum booksize across high-density Turán intervals](projects/extremal-booksize/p7g-high-density.md) | P7g | ⬜ | [✓](review/reports/r082.md#5-prior-work) |
| **331.** | [A purely atomic singular inner function in the uniform closure of the continuous ones](results/analysis-probability-and-optimization/r264-stephenson-discrete-singular/PROOF.md) | R264 | ⬜ | [✓](review/reports/r264.md#5-prior-work) |
| **332.** | [Sublinear quantitative Helly bounds at finite planar Helly number](projects/quantitative-helly-numbers/p9d-planar-sets.md) | P9d | ⬜ | [✓](review/reports/r094.md#5-prior-work) |
| **333.** | [The local Ehrhart polynomial of a lattice polytope of large width](results/discrete-geometry-and-tilings/wave-1-1-nill-local-ehrhart-proof/PROOF.md) | W1.1 | ✅ | [✓](review/reports/wave-1-1.md#5-prior-work) |
| **334.** | [Condorcet winner probabilities as voters and candidates grow](results/analysis-probability-and-optimization/r076-condorcet-winner-probability/PROOF.md) | R076 | ⚙️ | [✓](review/reports/r076.md#5-prior-work) |
| **334.** | [Sharp degree bounds for the number of linear extensions](projects/linear-extensions-and-order-polytopes/p6d-degree-bounds.md) | P6d | ⚙️ | [✓](review/reports/r081.md#5-prior-work) |
| **336.** | [Lachlan’s class and model-complete cores over equality](results/posets-and-topology/r483-lachlan-cores-over-equality/PROOF.md) | R483 | ⬜ | [✓](review/reports/r483.md#5-prior-work) |
| **337.** | [Proportional cutsets of order 1/n on every Boolean lattice level](results/posets-and-topology/r072-proportional-cutsets/PROOF.md) | R072 | ⚙️ | [✓](review/reports/r072.md#5-prior-work) |
| **337.** | [The typical logarithm of a positive Kostka number has order n⁷⁄⁸](results/enumerative-combinatorics/r086-positive-kostka-numbers/PROOF.md) | R086 | ⬜ | [✓](review/reports/r086.md#5-prior-work) |
| **339.** | [Brownian survival exponents for avoiding the bottom ranks](projects/brownian-ranks-and-first-passage/p10b-bottom-ranks.md) | P10b | ⬜ | [✓](review/reports/r083.md#5-prior-work) |
| **340.** | [A negative answer to Tarzi’s Cameron–Glynn age-algebra conjecture](results/posets-and-topology/r508-tarzi-cameron-glynn/PROOF.md) | R508 | ⬜ | [✓](review/reports/r508.md#5-prior-work) |
| **341.** | [Chromatic and Tutte equivalence by exact counting reductions](results/graphs-and-algorithms/r253-chromatic-and-tutte-equivalence/PROOF.md) | R253 | ⚙️ | [✓](review/reports/r253.md#5-prior-work) |
| **342.** | [A logarithmic transition in the volume of Poisson zero cells](projects/high-dimensional-poisson-cells/p17a-zero-cell.md) | P17a | ⬜ | [✓](review/reports/r039.md#5-prior-work) |
| **342.** | [A volume central limit theorem for the typical Poisson–Voronoi cell](projects/high-dimensional-poisson-cells/p17b-typical-cell.md) | P17b | ⬜ | [✓](review/reports/r070.md#5-prior-work) |
| **344.** | [Gibbs walks and joint equidistribution of irrational translates](results/number-theory-and-additive/r048-gibbs-walks-and-irrational-translates/PROOF.md) | R048 | ⬜ | [✓](review/reports/r048.md#5-prior-work) |
| **344.** | [Full-chain maximizers from towers of two- and three-dimensional cubes](partials/r036-towers-of-boolean-cubes/PROOF.md) | R036 | 🖥️ | [✓](review/reports/r036.md#5-prior-work) |
| **346.** | [Extremal linear extensions with few comparable or incomparable pairs](projects/linear-extensions-and-order-polytopes/p6e-sparse-orders.md) | P6e | ⬜ | [✓](review/reports/r085.md#5-prior-work) |
| **346.** | [Exact minimum booksize on intervals of edge densities](projects/extremal-booksize/p7h-exact-intervals.md) | P7h | ⚙️ | [✓](review/reports/r097.md#5-prior-work) |
| **348.** | [Sharp one-sided bounds for consecutive gaps on a circle](results/number-theory-and-additive/r113-one-sided-consecutive-gaps-on-a-circle/PROOF.md) | R113 | ⬜ | [✓](review/reports/r113.md#5-prior-work) |
| **348.** | [Gaussian and Tracy–Widom limits for Poisson cell shapes](projects/high-dimensional-poisson-cells/p17c-shape-fluctuations.md) | P17c | ⬜ | [✓](review/reports/r071.md#5-prior-work) |
| **350.** | [Non-isolated singularities in Smith’s Liénard class](results/analysis-probability-and-optimization/r538-lienard-infinite-paths/PROOF.md) | R538 | ⬜ | [✓](review/reports/r538.md#5-prior-work) |
| **351.** | [The permutohedron uniquely optimizes Hilbert distortion](results/discrete-geometry-and-tilings/wave-36-5-permutohedron-optimal-euclidean-distortion/PROOF.md) | W36.5 | ✅ | [✓](review/reports/wave-36-5.md#5-prior-work) |
| **351.** | [A disproof of Abundo–Pirozzi’s fractional integration conjecture](projects/fractional-brownian-persistence-and-conditioning/p4j-fractional-integration.md) | P4j | 🖥️ | [✓](review/reports/r102.md#5-prior-work) |
| **351.** | [Rational irrationality exponents for first-order Mahler equations](results/number-theory-and-additive/r091-first-order-mahler-numbers/PROOF.md) | R091 | ⬜ | [✓](review/reports/r091.md#5-prior-work) |
| | <a name="t5-major-advances"></a>**Tier 5. Major advances** (102) | | | |
| **354.** | [Optimal star discrepancy with Poisson correlations of every fixed order](results/number-theory-and-additive/r049-optimal-star-discrepancy-with-poisson-correlations/PROOF.md) | R049 | ⬜ | [✓](review/reports/r049.md#5-prior-work) |
| **355.** | [The odd-cycle Ramsey number with at most two colour changes](results/graphs-and-algorithms/wave-9-6-odd-few-color-cycle-full-proof/PROOF.md) | W9.6 | ✅ | [✓](review/reports/wave-9-6.md#5-prior-work) |
| **355.** | [Ramsey numbers for large even cycles versus even-rimmed wheels](results/graphs-and-algorithms/r051-even-cycles-versus-wheels/PROOF.md) | R051 | ⬜ | - |
| **357.** | [New factorial growth rates for classes of permutation tuples](results/enumerative-combinatorics/r080-factorial-speeds-of-permutation-tuples/PROOF.md) | R080 | ⚙️ | - |
| **358.** | [A Brownian limit for the crossing deficit of random tanglegrams](results/graphs-and-algorithms/r067-random-tanglegram-crossing-number/PROOF.md) | R067 | ⬜ | - |
| **359.** | [The leading term of Johnson graph metric dimension at fixed weight](results/graphs-and-algorithms/r093-johnson-metric-dimension/PROOF.md) | R093 | ⬜ | - |
| **360.** | [The sharp metric dimension coefficient 8/13 for Johnson triples](results/graphs-and-algorithms/wave-32-3-drera-spiga-johnson-triples/PROOF.md) | W32.3 | ✅ | [✓](review/reports/wave-32-3.md#5-prior-work) |
| **360.** | [The least first value of a random longest increasing subsequence](results/enumerative-combinatorics/wave-36-4-lis-first-value-limit/PROOF.md) | W36.4 | 🟡 | [✓](review/reports/wave-36-4.md#5-prior-work) |
| **362.** | [Sharp convergence rates for extreme gaps of a random walk](results/analysis-probability-and-optimization/r116-extreme-gaps-of-random-walks/PROOF.md) | R116 | ⬜ | - |
| **363.** | [An integral test for Halton–Kronecker discrepancy](projects/discrepancy-of-digital-and-hybrid-sequences/p15d-p15e-hybrid-discrepancy.md) | P15d | ⬜ | - |
| **364.** | [The maximum size of a neighbourly code and its equality cases](results/discrete-geometry-and-tilings/r105-neighbourly-codes/PROOF.md) | R105 | ⬜ | - |
| **365.** | [One-rank verification of simplicial face vectors and bipartite independence polynomials](results/posets-and-topology/r254-simplicial-face-totals/PROOF.md) | R254 | ⚙️ | [✓](review/reports/r254.md#5-prior-work) |
| **366.** | [Concise diagonal Kronecker coefficients](results/algebra-and-coding/r241-concise-diagonal-kronecker/PROOF.md) | R241 | 🖥️ | [✓](review/reports/r241.md#5-prior-work) |
| **367.** | [The interval Schur conjecture fails at four colors](results/number-theory-and-additive/wave-51-7-aragao-chapman-ortega-souza-interval-schur/PROOF.md) | W51.7 | ✅ | [✓](review/reports/wave-51-7.md#5-prior-work) |
| **368.** | [Walk ranks recover full information in Robbins’ problem](results/analysis-probability-and-optimization/r089-recovering-full-information-from-walk-ranks/PROOF.md) | R089 | ⬜ | - |
| **369.** | [Sharp bounds for clique-intersecting uniform hypergraphs](results/posets-and-topology/r075-clique-intersecting-hypergraphs/PROOF.md) | R075 | ⚙️ | - |
| **369.** | [Typical discrepancy of polynomial lattices with arbitrary monic moduli](projects/discrepancy-of-digital-and-hybrid-sequences/p15b-polynomial-lattices.md) | P15b | ⚙️ | [✓](review/reports/r096.md#5-prior-work) |
| **371.** | [Rigidity under a small mean shift of two multiplicative functions](results/number-theory-and-additive/r533-katai-mean-shift/PROOF.md) | R533 | ⬜ | [✓](review/reports/r533.md#5-prior-work) |
| **372.** | [Integer realizations of sumset-intersection spectra containing 1](results/number-theory-and-additive/wave-55-6-arbitrary-sumset-intersection-spectra-in-z/PROOF.md) | W55.6 | ✅ | [✓](review/reports/wave-55-6.md#5-prior-work) |
| **373.** | [Concise numbers of labeled graph realizations](results/enumerative-combinatorics/r239-concise-degree-sequences/PROOF.md) | R239 | ⚙️ | [✓](review/reports/r239.md#5-prior-work) |
| **374.** | [Concise Littlewood–Richardson coefficients](results/algebra-and-coding/r240-concise-littlewood-richardson/PROOF.md) | R240 | ⚙️ | [✓](review/reports/r240.md#5-prior-work) |
| **375.** | [Counting linear extensions of high-dimensional grids](projects/linear-extensions-and-order-polytopes/p6i-grid-orders.md) | P6i | ⚙️ | - |
| **376.** | [Sharp expansion bounds for short affine maps on a prime field](results/algebra-and-coding/r087-affine-expansion-on-a-prime-field/PROOF.md) | R087 | ⬜ | [✓](review/reports/r087.md#5-prior-work) |
| **377.** | [Infinite-path accumulation in polynomial acceleration equations](results/analysis-probability-and-optimization/r539-filipuk-halburd-infinite-paths/PROOF.md) | R539 | ⬜ | [✓](review/reports/r539.md#5-prior-work) |
| **378.** | [Nonpolytopality of Novik–Zheng Λ spheres beyond the cross-polytope](results/posets-and-topology/wave-14-4-lambda-sphere-nonpolytopality/PROOF.md) | W14.4 | ✅ | [✓](review/reports/wave-14-4.md#5-prior-work) |
| **379.** | [Sharp packing densities for higher-dimensional rooks](results/graphs-and-algorithms/r125-hypercube-rook-packings/PROOF.md) | R125 | ⬜ | - |
| **380.** | [Riemann–Liouville persistence as the Hurst index tends to zero](projects/fractional-brownian-persistence-and-conditioning/p4k-rough-endpoint.md) | P4k | ⬜ | - |
| **381.** | [A limit on sequential entropy arguments for union-closed sets](partials/r074-sequential-union-entropy-barrier/PROOF.md) | R074 | ⬜ | - |
| **382.** | [Stable finite-weight groups and the group-internal case of Simon’s question](results/posets-and-topology/r546-simon-stable-finite-weight-groups/PROOF.md) | R546 | ⬜ | [✓](review/reports/r546.md#5-prior-work) |
| **383.** | [Diagonal Ramsey numbers of even cycles with leaves at one vertex](results/graphs-and-algorithms/r104-even-cycles-with-leaves/PROOF.md) | R104 | ⚙️ | - |
| **384.** | [Equality of binary linear-code weight enumerators is C_=P-complete](results/algebra-and-coding/wave-41-8-binary-weight-enumerator-equality/PROOF.md) | W41.8 | 🟡 | [✓](review/reports/wave-41-8.md#5-prior-work) |
| **384.** | [A negative answer to Elizalde–Noy Question 7.2](results/enumerative-combinatorics/wave-5-6-consecutive-avoidance-not-entire/PROOF.md) | W5.6 | ✅ | [✓](review/reports/wave-5-6.md#5-prior-work) |
| **384.** | [Exact minimum degree-six monomial covers for every n](results/discrete-geometry-and-tilings/audit-2-3-sextic-minimum-monomial-covers/PROOF.md) | A.2.3 | ✅ | [✓](review/reports/audit-2-3.md#5-prior-work) |
| **387.** | [Sharp product bounds for constant weighted cross-intersections](self-posed/r136-weighted-constant-cross-intersections/PROOF.md) | R136 | 🖥️ | [✓](review/PRIOR-WORK.md#novelty-r136) |
| **388.** | [Prime-support deletion thresholds near full density](projects/prime-supports-and-deletion-thresholds/p16b-deletion-thresholds.md) | P16b | ⬜ | [✓](review/PRIOR-WORK.md#novelty-p16b) |
| **389.** | [Packing disjoint Cayley trees at positive density](results/graphs-and-algorithms/r101-cayley-tree-packings/PROOF.md) | R101 | ⚙️ | - |
| **390.** | [Speyer’s nominal penultimate coefficient in every rank](projects/speyer-g-polynomial-and-panzer-n2/proofs/penultimate.md) | P2b | ✅ | [✓](review/reports/p2b.md#5-prior-work) |
| **391.** | [A sharper diagonal Ramsey bound for wheels with even rims](partials/r095-diagonal-wheel-ramsey-bound/PROOF.md) | R095 | ⬜ | - |
| **392.** | [Large chip-firing periods from one or two reversed arcs](results/graphs-and-algorithms/r119-chip-firing-maximum-periods/PROOF.md) | R119 | ⚙️ | - |
| **392.** | [Sharp local coplanarity bounds at points of definite curvature](projects/coplanarity-on-smooth-manifolds/p13c-definite-curvature.md) | P13c | ⬜ | [✓](review/reports/r110.md#5-prior-work) |
| **394.** | [Sharp asymptotics for batch codes with a fixed excess of items](results/algebra-and-coding/r100-combinatorial-batch-codes-with-fixed-item-excess/PROOF.md) | R100 | ⚙️ | - |
| **395.** | [Exact onset of root-count stabilization for monic p-adic polynomials](results/algebra-and-coding/audit-a3-monic-padic-root-stabilization/PROOF.md) | A.A3 | ✅ | [✓](review/reports/audit-a3.md#5-prior-work) |
| **395.** | [The zero-radius forest theorem and an exact singleton law](results/analysis-probability-and-optimization/wave-51-2-berzunza-ojeda-janson-zero-radius-forests/PROOF.md) | W51.2 | ✅ | [✓](review/reports/wave-51-2.md#5-prior-work) |
| **397.** | [A subquadratic construction for integer sumset races](partials/r120-sumset-races/PROOF.md) | R120 | ⚙️ | - |
| **398.** | [The minimum number of Eulerian orientations up to a constant factor](results/graphs-and-algorithms/r121-eulerian-orientations/PROOF.md) | R121 | ⬜ | - |
| **399.** | [Optimal nonadaptive sign measurements on the folded cube](partials/r130-folded-cube-measurements/PROOF.md) | R130 | ⚙️ | - |
| **400.** | [Nonrepetitive chromatic roots are dense in the complex plane](results/graphs-and-algorithms/r066-nonrepetitive-chromatic-roots/PROOF.md) | R066 | ⬜ | - |
| **401.** | [An exploration bound for the randomly oriented Manhattan walk](results/analysis-probability-and-optimization/r503-manhattan-redner/PROOF.md) | R503 | ⚙️ | [✓](review/reports/r503.md#5-prior-work) |
| **402.** | [Three triangle densities at the Edwards book threshold](projects/extremal-booksize/p7i-triangle-densities.md) | P7i | ⚙️ | - |
| **403.** | [A quadratic identity for completely multiplicative functions on the Gaussian integers](results/number-theory-and-additive/r541-gaussian-quadratic/PROOF.md) | R541 | ⬜ | [✓](review/reports/r541.md#5-prior-work) |
| **404.** | [A diameter bound for multicolored Sperner simplices](results/posets-and-topology/wave-4-5-sperner-multicolor-proof/PROOF.md) | W4.5 | ✅ | [✓](review/reports/wave-4-5.md#5-prior-work) |
| **404.** | [Planar drawings can require arbitrarily many disjoint convex curves](results/discrete-geometry-and-tilings/wave-15-7-disjoint-convex-curve-support/PROOF.md) | W15.7 | ⚙️ | [✓](review/reports/wave-15-7.md#5-prior-work) |
| **404.** | [Ku’s grid-density conjectures and a torus counterexample](results/discrete-geometry-and-tilings/wave-20-8-monochromatic-grid-density-conjectures/PROOF.md) | W20.8 | 🟡 | [✓](review/reports/wave-20-8.md#5-prior-work) |
| **407.** | [Small balls and no large anticomplete pairs in vertex-transitive graphs](results/graphs-and-algorithms/r103-small-balls-in-vertex-transitive-graphs/PROOF.md) | R103 | ⬜ | - |
| **408.** | [A parity gap for triangle-free multiple covers at the zero-rate threshold](partials/r073-triangle-free-multiple-covers/PROOF.md) | R073 | ⚙️ | - |
| **409.** | [Counting minimal strong digraphs through the linear term](partials/r088-minimal-strong-digraphs/PROOF.md) | R088 | ⚙️ | - |
| **409.** | [The extremal tanglegram crossing deficit is linear at every size](results/graphs-and-algorithms/r069-extremal-tanglegrams/PROOF.md) | R069 | ⬜ | - |
| **411.** | [The exponential growth constant for random interval orders](projects/linear-extensions-and-order-polytopes/p6g-interval-orders.md) | P6g | ⬜ | - |
| **412.** | [Exponential growth of cyclic reverse layered permutations](results/enumerative-combinatorics/r117-cyclic-pattern-avoidance/PROOF.md) | R117 | 🖥️ | - |
| **413.** | [Persistence of a positive majority of Brownian particles](projects/brownian-ranks-and-first-passage/p10f-majority.md) | P10f | ⬜ | - |
| **414.** | [Sharp simultaneous Ehrhart lower bounds in high dimensions](partials/audit-b10-tsuchiya-ehrhart-simultaneous-asymptotic/PROOF.md) | A.B10 | ⚙️ | [✓](review/reports/audit-b10.md#5-prior-work) |
| **414.** | [Strict unimodality of labelled triangle-free graph counts for large n](partials/audit-a6-triangle-free-eventual-unimodality/PROOF.md) | A.A6 | ⚙️ | [✓](review/reports/audit-a6.md#5-prior-work) |
| **414.** | [Zero-total forms: existence criterion and sharp divisor](projects/sarkozy-sos-problem-7-1/01-ordered-total-zero.md) | P3b | ⚙️ | [✓](review/reports/p3b.md#5-prior-work) |
| **417.** | [Piecewise-linear and birational rowmotion on alt ν-Tamari lattices](partials/r118-tamari-rowmotion/PROOF.md) | R118 | ⚙️ | - |
| **418.** | [Sharp online carpooling discrepancy at all time horizons](results/analysis-probability-and-optimization/r123-online-carpooling/PROOF.md) | R123 | ⬜ | - |
| **419.** | [The exact C₄-free extremal number on 70 vertices is 301](results/graphs-and-algorithms/wave-39-8-c4-free-extremal-70-vertices/PROOF.md) | W39.8 | ✅ | [✓](review/reports/wave-39-8.md#5-prior-work) |
| **420.** | [Perfect matching counts modulo eight in random graphs](projects/random-matching-counts-modulo-integers/p14b-graph-matchings.md) | P14b | ⚙️ | - |
| **421.** | [Moving averages can fail unimodality in random grid extensions](projects/linear-extensions-and-order-polytopes/p6j-moving-averages.md) | P6j | ⚙️ | - |
| **421.** | [The probability of a prescribed antichain order in a linear extension](projects/linear-extensions-and-order-polytopes/p6h-antichain-orders.md) | P6h | ⬜ | - |
| **423.** | [Exact invariant triangulation denominator for two regular simplexes](results/discrete-geometry-and-tilings/wave-19-1-product-simplex-exact-triangulation-denominator/PROOF.md) | W19.1 | ✅ | [✓](review/reports/wave-19-1.md#5-prior-work) |
| **423.** | [Every exposed red cherry is optimal](results/graphs-and-algorithms/wave-54-6-convex-grabbing-greedy/PROOF.md) | W54.6 | ✅ | [✓](review/reports/wave-54-6.md#5-prior-work) |
| **425.** | [Panzer’s two identities for Speyer polynomials of graphs](projects/speyer-g-polynomial-and-panzer-n2/p2m-panzer-identities.md) | P2m | ⚙️ | - |
| **426.** | [Minimum monochromatic four-cycle packings at even plane orders](partials/wave-7-1-monochromatic-c4-exact-even-plane-orders/PROOF.md) | W7.1 | ⚙️ | [✓](review/reports/wave-7-1.md#5-prior-work) |
| **426.** | [Exact quadratic Steiner sparsifiers at bounded treewidth](partials/wave-5-7-steiner-sparsifiers-bounded-treewidth/PROOF.md) | W5.7 | ✅ | [✓](review/reports/wave-5-7.md#5-prior-work) |
| **428.** | [Large gaps for binary quadratic forms with varying discriminant](partials/r134-gaps-for-binary-quadratic-forms/PROOF.md) | R134 | ⬜ | - |
| **429.** | [Exact law for the number of patterns in a random permutation](results/enumerative-combinatorics/wave-24-3-random-permutation-pattern-law/PROOF.md) | W24.3 | ⚙️ | [✓](review/reports/wave-24-3.md#5-prior-work) |
| **430.** | [Relative asymptotics for avoiding layered set partitions](results/enumerative-combinatorics/r090-layered-set-partition-avoidance/PROOF.md) | R090 | ⬜ | - |
| **430.** | [Fluctuations of distinct palindromes and squares in random words](self-posed/r109-distinct-palindromes-and-squares/PROOF.md) | R109 | ⬜ | - |
| **432.** | [PSD zero forcing for Steiner triple system incidence graphs](results/graphs-and-algorithms/wave-32-6-deaett-hall-steiner-psd-zero-forcing/PROOF.md) | W32.6 | ✅ | [✓](review/reports/wave-32-6.md#5-prior-work) |
| **432.** | [Composite group counts in three dimensions](projects/colorful-convex-partitions/README.md#theorem-register) | P1b | 🖥️ | [✓](review/reports/p1b.md#5-prior-work) |
| **432.** | [Signed lists of lengths two through four](projects/sarkozy-sos-problem-7-1/mixed-sign-arity-four.md) | P3c | ⚙️ | [✓](review/reports/p3c.md#5-prior-work) |
| **435.** | [Draft: A common variational limit for online random-weight spanning trees](results/analysis-probability-and-optimization/r325-online-mst/PROOF.md) | R325 | 🖥️ | - |
| **436.** | [Draft: Logarithmic counts of inequivalent convex lattice polygons](results/discrete-geometry-and-tilings/r326-arnold-lattice-polygon-constant/PROOF.md) | R326 | ⬜ | - |
| **437.** | [Draft: Limit shapes of lattice zonotopes in arbitrary convex containers](results/discrete-geometry-and-tilings/r327-zonotope-limit-shape/PROOF.md) | R327 | ⬜ | - |
| **438.** | [Logarithmic first-order depth for random graphs of polynomial average degree](results/graphs-and-algorithms/r328-first-order-graph-depth/PROOF.md) | R328 | ⬜ | [✓](review/reports/r328.md#5-prior-work) |
| **439.** | [Superrecursive gaps at successive alternation levels for graph definitions](results/graphs-and-algorithms/r329-first-order-alternation-gaps/PROOF.md) | R329 | ⬜ | [✓](review/reports/r329.md#5-prior-work) |
| **440.** | [Draft: Superrecursive first-order succinctness on subcubic planar graphs](results/graphs-and-algorithms/r330-planar-fo-succinctness/PROOF.md) | R330 | ⬜ | - |
| **441.** | [Draft: Computing the first-order logical depth of finite graphs](results/graphs-and-algorithms/r331-luczak-logical-depth/PROOF.md) | R331 | ⬜ | - |
| **442.** | [Draft: Sharp first-order graph description lengths with simultaneous depth and width bounds](results/graphs-and-algorithms/r332-first-order-graph-length/PROOF.md) | R332 | ⬜ | - |
| **443.** | [One infinite set with squarefree sums at an improved counting scale](results/number-theory-and-additive/r545-erdos-squarefree-infinite-sums/INFINITE.md) | R545 | ⬜ | [✓](review/reports/r545.md#5-prior-work) |
| **444.** | [Draft: Polynomial probability rates for MSO on random mappings](results/enumerative-combinatorics/r333-woods-mso-mappings/PROOF.md) | R333 | ⬜ | - |
| **445.** | [Draft: All-order first-order probabilities for sparse relations and random maps](results/posets-and-topology/r334-lynch-extended-convergence/PROOF.md) | R334 | ⬜ | - |
| **446.** | [Draft: Computable profiles for monadic logic on random regular graphs](results/posets-and-topology/r335-lynch-regular-mso/PROOF.md) | R335 | ⬜ | - |
| **447.** | [A Fuchsian subfield theorem over small coefficient fields](results/analysis-probability-and-optimization/r543-malmquist-finite-branching/PROOF.md) | R543 | ⬜ | [✓](review/reports/r543.md#5-prior-work) |
| **448.** | [Draft: A staircase of density thresholds for sparse additive subbases](self-posed/r338-sparse-subbases/PROOF.md) | R338 | ⬜ | - |
| **449.** | [Partial draft: Prescribed representation counts in abelian groups and cancellative semigroups](partials/r341-additive-representation-profiles/PROOF.md) | R341 | ⚙️ | - |
| **450.** | [Draft: Prescribing subtree counts in subcubic caterpillars of logarithmic order](results/graphs-and-algorithms/r266-concise-subcubic-subtrees/PROOF.md) | R266 | 🖥️ | - |
| **451.** | [Partial draft: Canonical arithmetic from unary equicardinality on sparse random graphs](partials/r343-haber-shelah-sparse-arithmetic/PROOF.md) | R343 | ⬜ | - |
| **452.** | [Draft: Forcing planar models in higher-memory first-order spectra](results/graphs-and-algorithms/r345-dawar-kopczynski-forced-planar-spectra/PROOF.md) | R345 | ⬜ | - |
| **453.** | [A shy reflected Brownian coupling with no fixed rigid realization](results/analysis-probability-and-optimization/r346-shy-reflected-brownian-coupling/PROOF.md) | R346 | ⚙️ | [✓](review/reports/r346.md#5-prior-work) |
| **454.** | [Draft: The largest nonzero level of a coprime-additive function](results/number-theory-and-additive/r270-erdos-ruzsa-sarkozy-additive-level/PROOF.md) | R270 | ⬜ | - |
| **455.** | [Partial draft: The exact three-row Heller constant and eventual quasi-linearity of simple column counts](partials/r363-rank-three-modular-column-numbers/PROOF.md) | R363 | 🖥️ | - |
| | <a name="t6-strong-general-results"></a>**Tier 6. Strong general results** (88) | | | |
| **456.** | [Every K2,3-free graph with a medico vertex is a partial cube](results/graphs-and-algorithms/wave-27-8-k-median-partial-cube-embedding/PROOF.md) | W27.8 | ✅ | [✓](review/reports/wave-27-8.md#5-prior-work) |
| **456.** | [Classifying triplets in random ordered hypermatchings](results/graphs-and-algorithms/wave-51-6-dudek-grytczuk-przybylo-rucinski-nonharmonious-triples/PROOF.md) | W51.6 | ⬜ | [✓](review/reports/wave-51-6.md#5-prior-work) |
| **458.** | [Sharp discrepancy bounds for binary nested perfect necklaces](projects/discrepancy-of-digital-and-hybrid-sequences/p15f-perfect-necklaces.md) | P15f | ⬜ | - |
| **459.** | [Periodic asymptotics for invariant sets of Ewens permutations](results/enumerative-combinatorics/r131-ewens-invariant-sets/PROOF.md) | R131 | ⬜ | - |
| **460.** | [Quadratic failure near the symmetric rendezvous threshold](partials/r122-symmetric-rendezvous-at-the-deadline/PROOF.md) | R122 | ⬜ | [✓](review/reports/r122.md#5-prior-work) |
| **461.** | [Negative coefficients for m > 4 in Andrews–El Bachraoui Problem 1](results/number-theory-and-additive/audit-1-1-andrews-el-bachraoui-open-problem-1/PROOF.md) | A.1.1 | 🟢 | [✓](review/reports/audit-1-1.md#5-prior-work) |
| **462.** | [Intersections containing translates with logarithmic separation](partials/r111-separated-translates/PROOF.md) | R111 | ⬜ | - |
| **463.** | [Extremal graphs for weighted adjacency spread](results/graphs-and-algorithms/r112-weighted-adjacency-spread/PROOF.md) | R112 | 🖥️ | - |
| **464.** | [Minimum clumsy-packing density for connected mixed palettes](results/discrete-geometry-and-tilings/audit-a4-connected-clumsy-palette-density/PROOF.md) | A.A4 | ✅ | [✓](review/reports/audit-a4.md#5-prior-work) |
| **464.** | [Manin matrix varieties are reducible and not Cohen–Macaulay](results/algebra-and-coding/wave-36-1-manin-variety-two-components/PROOF.md) | W36.1 | ⚙️ | [✓](review/reports/wave-36-1.md#5-prior-work) |
| **466.** | [Algebraic independence of limiting border probabilities for words](self-posed/r149-border-probabilities/PROOF.md) | R149 | ⚙️ | - |
| **467.** | [Uniform metric bounds for quadratic discrepancy in fixed dimension](partials/r141-metric-quadratic-discrepancy/PROOF.md) | R141 | ⬜ | - |
| **468.** | [Escape from singularity in the incremental random-matrix walk](results/analysis-probability-and-optimization/wave-42-2-random-matrix-walk-singularity/PROOF.md) | W42.2 | ⚙️ | [✓](review/reports/wave-42-2.md#5-prior-work) |
| **468.** | [Counterexamples to the normalized curvature–diameter conjecture](results/graphs-and-algorithms/wave-2-5-curvature-counterexample-hypercube-blowups/PROOF.md) | W2.5 | ✅ | [✓](review/reports/wave-2-5.md#5-prior-work) |
| **468.** | [Unweighted determinant minors fail the Sperner property](results/posets-and-topology/audit-d7-determinant-sperner-mo288872/PROOF.md) | A.D7 | ✅ | [✓](review/reports/audit-d7.md#5-prior-work) |
| **471.** | [From expected prefix discrepancy to terminal failure probabilities](results/analysis-probability-and-optimization/r124-terminal-discrepancy/PROOF.md) | R124 | ⬜ | - |
| **472.** | [A sphere whose canonical 2-stacked filling is not a topological ball](results/posets-and-topology/wave-3-8-stacked-filling-double-suspension-counterexample/PROOF.md) | W3.8 | ⬜ | [✓](review/reports/wave-3-8.md#5-prior-work) |
| **472.** | [Exact positions of the unique Erdős–Szekeres subsequence](results/enumerative-combinatorics/wave-45-3-unique-erdos-szekeres-positions/PROOF.md) | W45.3 | ✅ | [✓](review/reports/wave-45-3.md#5-prior-work) |
| **472.** | [The binomial-basis coefficients of nested binomials are log-concave](results/enumerative-combinatorics/wave-59-2-nested-binomial-log-concavity/PROOF.md) | W59.2 | ✅ | [✓](review/reports/wave-59-2.md#5-prior-work) |
| **475.** | [Sharp simplex covering with collinear interior points and a weighted projection counterexample](results/discrete-geometry-and-tilings/r236-css-simplex-covering/PROOF.md) | R236 | ⬜ | [✓](review/reports/r236.md#5-prior-work) |
| **476.** | [Sharp bounds for disjoint coverings with one repeated modulus](results/number-theory-and-additive/r142-one-repeated-modulus/PROOF.md) | R142 | ⚙️ | [✓](review/reports/r142.md#5-prior-work) |
| **477.** | [The unrestricted inducibility of Q4 is 1/2](results/graphs-and-algorithms/wave-4-3-q4-unrestricted-inducibility/PROOF.md) | W4.3 | ✅ | [✓](review/reports/wave-4-3.md#5-prior-work) |
| **477.** | [The escaping local limits of every Fermat spiral](results/discrete-geometry-and-tilings/wave-14-2-fermat-spiral-chabauty-limits/PROOF.md) | W14.2 | ⚙️ | [✓](review/reports/wave-14-2.md#5-prior-work) |
| **477.** | [Simple adjacency spectrum of Feigenbaum graphs at all levels n >= 2](results/graphs-and-algorithms/audit-2-5-feigenbaum-simple-spectrum/PROOF.md) | A.2.5 | ✅ | [✓](review/reports/audit-2-5.md#5-prior-work) |
| **480.** | [Divergence rates for optimal expected rank loss in secretary problems](self-posed/r145-divergence-rates-for-secretary-losses/PROOF.md) | R145 | ⬜ | - |
| **481.** | [Microscopic Poisson statistics can miss anomalies at larger scales](results/number-theory-and-additive/r144-inhomogeneous-poisson-correlations/PROOF.md) | R144 | ⬜ | [✓](review/reports/r144.md#5-prior-work) |
| **482.** | [Arithmetic-free quartic threshold for Wilf (draft)](partials/wave-1-5-wilf-quartic-bound-draft/PROOF.md) | W1.5 | ⬜ | [✓](review/reports/wave-1-5.md#5-prior-work) |
| **482.** | [Clustered-majority theorem](projects/colorful-convex-partitions/01-clustered-majority.md) | P1d | ⚙️ | [✓](review/reports/p1d.md#5-prior-work) |
| **484.** | [Real-rooted descents of (n−4)-stack-sortable permutations](results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/PROOF.md) | W56.7 | ✅ | [✓](review/reports/wave-56-7.md#5-prior-work) |
| **485.** | [SOS-hyperbolicity of derivatives of definite symmetric pencils](self-posed/r129-directional-hermite-matrices/PROOF.md) | R129 | ⬜ | - |
| **486.** | [Two asymptotic regimes for Stanley’s alternating-block subsequences](results/analysis-probability-and-optimization/wave-60-7-mo210098-stanley-crossover/PROOF.md) | W60.7 | ⚙️ | [✓](review/reports/wave-60-7.md#5-prior-work) |
| **487.** | [Improved discrepancy bounds for Hammersley–lattice point sets](projects/discrepancy-of-digital-and-hybrid-sequences/p15d-p15e-hybrid-discrepancy.md#5-a-finite-corollary) | P15e | ⬜ | - |
| **488.** | [No uniform single-direction recurrence for the LIS array](results/enumerative-combinatorics/wave-53-7-lis-bivariate-nonholonomic/PROOF.md) | W53.7 | ⬜ | [✓](review/reports/wave-53-7.md#5-prior-work) |
| **488.** | [The sharp constant 81215/144144 for closed-neighborhood maxima](self-posed/audit-c3-closed-neighborhood-maxima-sharp-constant/PROOF.md) | A.C3 | ✅ | [✓](review/reports/audit-c3.md#5-prior-work) |
| **490.** | [Strict log-concavity across the seaweed index range for large sizes](partials/r148-seaweed-log-concavity/PROOF.md) | R148 | ⚙️ | - |
| **491.** | [Sharp intersection bounds for typical uniform hypergraph targets](self-posed/r128-typical-hypergraph-targets/PROOF.md) | R128 | ⬜ | - |
| **492.** | [The sharp worst-case norm of a compressed random permutation](results/analysis-probability-and-optimization/wave-42-6-random-permutation-compression/PROOF.md) | W42.6 | ✅ | [✓](review/reports/wave-42-6.md#5-prior-work) |
| **492.** | [A uniform additive constant in online component stopping on trees](results/graphs-and-algorithms/wave-32-7-lason-online-tree-components-constant/PROOF.md) | W32.7 | ⬜ | [✓](review/reports/wave-32-7.md#5-prior-work) |
| **492.** | [Log-free bounds for the diameter of sumset races](partials/audit-b8-sumset-race-diameter-bounds/PROOF.md) | A.B8 | ⬜ | [✓](review/reports/audit-b8.md#5-prior-work) |
| **492.** | [Low-rank Speyer positivity through five; cubic through six](projects/speyer-g-polynomial-and-panzer-n2/proofs/low-rank.md) | P2c | ✅ | [✓](review/reports/p2c.md#5-prior-work) |
| **496.** | [Smooth neighbors of prime multiples](results/number-theory-and-additive/r544-katai-smooth-neighbors/PROOF.md) | R544 | ⬜ | [✓](review/reports/r544.md#5-prior-work) |
| **496.** | [Two ranges of Klivans–Reiner positivity](results/enumerative-combinatorics/r547-klivans-reiner-positivity/PARTIAL.md) | R547 | ⬜ | [✓](review/reports/r547.md#5-prior-work) |
| **498.** | [The Feigenbaum empirical spectral distribution has a continuous limit](results/graphs-and-algorithms/wave-11-f-feigenbaum-spectral-limit/PROOF.md) | W11.F | ✅ | [✓](review/reports/wave-11-f.md#5-prior-work) |
| **498.** | [The leading logarithm of the number of minimally strong digraphs](partials/wave-46-8-minimally-strong-digraph-log-asymptotics/PROOF.md) | W46.8 | ⚙️ | [✓](review/reports/wave-46-8.md#5-prior-work) |
| **498.** | [First-cut obstructions for colorful convex partitions](projects/colorful-convex-partitions/06-three-group-obstruction-and-dimension-lift.md) | P1c | 🖥️ | [✓](review/reports/p1c.md#5-prior-work) |
| **501.** | [The optimal symmetric rendezvous curve for deadlines just above one](partials/r132-first-interval-above-one-in-symmetric-rendezvous/PROOF.md) | R132 | ⬜ | [✓](review/reports/r132.md#5-prior-work) |
| **502.** | [Exact covering numbers for subspaces meeting a fixed flat](partials/r154-covering-subspaces-meeting-a-fixed-flat/PROOF.md) | R154 | ⬜ | - |
| **503.** | [Exact planar specialty for every exceptional edge count](results/graphs-and-algorithms/wave-45-5-planar-specialty-question-24/PROOF.md) | W45.5 | 🟢 | [✓](review/reports/wave-45-5.md#5-prior-work) |
| **504.** | [Avoiding abstract squares with planar constraint graphs](results/enumerative-combinatorics/wave-51-3-grytczuk-pawlik-pleszczynski-planar-abstract-squares/PROOF.md) | W51.3 | ⚙️ | [✓](review/reports/wave-51-3.md#5-prior-work) |
| **505.** | [Carousel tournament inducibility within a universal factor](partials/r127-carousel-tournaments/PROOF.md) | R127 | ⬜ | - |
| **506.** | [The exact six-point lattice Helly number in every dimension](projects/quantitative-helly-numbers/p9c-six-points.md) | P9c | 🖥️ | - |
| **507.** | [A classification and character formula for the anchored factorizations](results/algebra-and-coding/wave-60-6-mo228710-anchored-factorizations/PROOF.md) | W60.6 | 🟡 | [✓](review/reports/wave-60-6.md#5-prior-work) |
| **507.** | [Minimum spanning-tree leaf covers via separator coloring](results/graphs-and-algorithms/wave-45-8-spanning-tree-leaf-cover/PROOF.md) | W45.8 | ⚙️ | [✓](review/reports/wave-45-8.md#5-prior-work) |
| **507.** | [A criterion for all triples of prefix reversals](results/enumerative-combinatorics/wave-16-2-pancake-prefix-reversal-full-test/PROOF.md) | W16.2 | 🟡 | [✓](review/reports/wave-16-2.md#5-prior-work) |
| **507.** | [The sharp one-third translate packing bound for solvable groups](self-posed/wave-42-1-prescribed-size-solvable-group-tiling/PROOF.md) | W42.1 | ✅ | [✓](review/reports/wave-42-1.md#5-prior-work) |
| **511.** | [The limiting law of a random binary permanent modulo eight](projects/random-matching-counts-modulo-integers/p14c-binary-permanent.md) | P14c | ⬜ | - |
| **512.** | [Mixed-sign existence criteria in arbitrary arity](projects/sarkozy-sos-problem-7-1/05-signed-families.md) | P3d | ⚙️ | [✓](review/reports/p3d.md#5-prior-work) |
| **512.** | [Panzer’s second invariant for three graph families](projects/speyer-g-polynomial-and-panzer-n2/proofs/panzer-n2.md) | P2d | 🖥️ | [✓](review/reports/p2d.md#5-prior-work) |
| **512.** | [Clone-block, terminal-block and ordinary-flat identities](projects/speyer-g-polynomial-and-panzer-n2/proofs/clone-recursion.md) | P2e | ⚙️ | [✓](review/reports/p2e.md#5-prior-work) |
| **515.** | [Twelve edge deletions at the spectral Moore bipartiteness threshold](partials/r151-spectral-moore-transition/PROOF.md) | R151 | ⬜ | - |
| **516.** | [Computing limiting values in symmetric rendezvous](partials/r158-rendezvous-strategy-compression/PROOF.md) | R158 | ⬜ | - |
| **517.** | [Minimum bases and extremizers for coloopless paving matroids](self-posed/wave-49-1-coloopless-paving-extremal-bases/PROOF.md) | W49.1 | ✅ | [✓](review/reports/wave-49-1.md#5-prior-work) |
| **518.** | [Prime-power colorful partitions by splitting a color into digit packets](projects/colorful-convex-partitions/p1g-prime-power-partitions.md) | P1g | ⬜ | - |
| **519.** | [Two-clique-coloring one-bend grid paths is NP-complete](results/graphs-and-algorithms/r161-clique-coloring-one-bend-grid-paths/PROOF.md) | R161 | ⚙️ | - |
| **520.** | [Chu proof packet: precise combined scope](results/number-theory-and-additive/wave-2-1-chu-scope-audit/PROOF.md) | W2.1 | ⬜ | [✓](review/reports/wave-2-1.md#5-prior-work) |
| **520.** | [A uniform genus bound for deformed monotone Hurwitz interlacing](partials/wave-16-6-monotone-hurwitz-uniform-genus/PROOF.md) | W16.6 | ⚙️ | [✓](review/reports/wave-16-6.md#5-prior-work) |
| **522.** | [An invertible bipartite graph whose permanent resists one edit](results/algebra-and-coding/wave-10-4-dense-permanent-one-edit-counterexample/PROOF.md) | W10.4 | ✅ | [✓](review/reports/wave-10-4.md#5-prior-work) |
| **523.** | [Partial draft: Exceptional slopes for prime pairs on irrational lines](partials/r339-prime-pairs-irrational-lines/PROOF.md) | R339 | ⬜ | - |
| **524.** | [Partial draft: The secondary exponent in Erdős’s cofactor problem](partials/r340-cofactor-secondary-exponent/PROOF.md) | R340 | ⬜ | - |
| **525.** | [Draft: Independent-set counts of caterpillars have density zero](results/graphs-and-algorithms/r267-caterpillar-independent-set-density/PROOF.md) | R267 | ⚙️ | - |
| **526.** | [Partial draft: A uniform upper exponent for coprime consecutive divisor pairs](partials/r344-coprime-divisor-pairs-upper/PROOF.md) | R344 | ⬜ | - |
| **527.** | [Partial draft: Uniform hypergraph colorings with fixed additive slack](partials/r348-raigorodskii-fixed-slack-colorings/PROOF.md) | R348 | ⚙️ | - |
| **528.** | [Partial draft: An initial interval of absolute tournament Pfaffians](partials/r349-seidel-tournament-pfaffians/PROOF.md) | R349 | ⚙️ | - |
| **529.** | [Draft: Three congruent ellipsoids obstruct simultaneous lattice translation](results/discrete-geometry-and-tilings/r352-malikiosis-simultaneous-translations/PROOF.md) | R352 | ⬜ | - |
| **530.** | [Partial draft: A power gain in the representation excess of square complements](partials/r353-square-complement-excess/PROOF.md) | R353 | ⚙️ | - |
| **531.** | [Draft: Maximal failure of total-variation convergence in a stable two-server queue](results/analysis-probability-and-optimization/r354-fcfs-foss-total-variation/PROOF.md) | R354 | ⬜ | - |
| **532.** | [Partial draft: The sharp load-only guarantee for joining the shortest queue](partials/r355-foss-jsq/PROOF.md) | R355 | ⚙️ | - |
| **533.** | [Draft: The sharp asymptotic price of Haar seeding for growing random balls](results/analysis-probability-and-optimization/r356-aldous-growing-balls-haar/PROOF.md) | R356 | ⬜ | - |
| **534.** | [Sharp concentration at every minimizing law for growing random balls](results/analysis-probability-and-optimization/r357-aldous-optimal-seed-concentration/PROOF.md) | R357 | ⬜ | [✓](review/reports/r357.md#5-prior-work) |
| **535.** | [Draft: A minimal prime graph with nonminimal prime age](results/posets-and-topology/r358-oudrar-pouzet-zaguia-singular-prime/PROOF.md) | R358 | ⬜ | - |
| **536.** | [Partial draft: Moments below 4.1 for gaps between squarefree numbers](partials/r359-squarefree-gap-moments/PROOF.md) | R359 | ⬜ | - |
| **537.** | [Draft: A restricted Johnson–Mehl cover-time law for rectangular boxes](results/analysis-probability-and-optimization/r360-restricted-johnson-mehl-box/PROOF.md) | R360 | ⬜ | - |
| **538.** | [Draft: A finite rational construction of lattice completions](results/discrete-geometry-and-tilings/r362-codenotti-freyer-lattice-completion/PROOF.md) | R362 | ⬜ | - |
| **539.** | [Partial draft: Universal lattice-point enlargements in the plane and finite bounds in higher dimensions](partials/r364-betke-wills-enlargements/PROOF.md) | R364 | ⬜ | - |
| **540.** | [Partial draft: Regular variation for harmonic equal-LCM avoidance](partials/r365-equal-lcm-regular-variation/PROOF.md) | R365 | ⬜ | - |
| **541.** | [Draft: Power costs and start-up losses in fully dynamic matching on the line](results/analysis-probability-and-optimization/r366-dynamic-spatial-matching-powers/PROOF.md) | R366 | ⬜ | - |
| **542.** | [Draft: Two-colour well-quasi-ordering without heredity](results/graphs-and-algorithms/r367-nonhereditary-two-colour-wqo/PROOF.md) | R367 | ⬜ | - |
| **543.** | [Partial draft: Blumenthal rigidity at unramified endpoints and under double transitivity](partials/r395-blumenthal-maximum-modulus/PROOF.md) | R395 | ⬜ | - |
| | <a name="t7-strong-scoped-advances"></a>**Tier 7. Strong scoped advances** (51) | | | |
| **544.** | [A regular irreducible CIS graph need not be vertex-transitive](results/graphs-and-algorithms/wave-33-2-dobson-regular-cis-counterexample/PROOF.md) | W33.2 | 🟡 | [✓](review/reports/wave-33-2.md#5-prior-work) |
| **545.** | [Counting period sets of words with small least period](self-posed/r152-small-basic-periods/PROOF.md) | R152 | ⚙️ | - |
| **546.** | [The logarithmic correction to alternating-permutation embeddings](results/analysis-probability-and-optimization/wave-31-8-online-embedding-alternating-asymptotic/PROOF.md) | W31.8 | ⚙️ | [✓](review/reports/wave-31-8.md#5-prior-work) |
| **546.** | [Counting word-trees for arbitrary words](results/enumerative-combinatorics/wave-53-1-chapuy-word-trees/PROOF.md) | W53.1 | ✅ | [✓](review/reports/wave-53-1.md#5-prior-work) |
| **548.** | [When the simplex bound for equilateral sets fails near two and four](partials/r170-equilateral-sets-near-two-and-four/PROOF.md) | R170 | ⬜ | - |
| **549.** | [A finite commutative medial magma with no large row matching](results/algebra-and-coding/wave-38-1-medial-magma-matching-counterexample/PROOF.md) | W38.1 | 🟡 | [✓](review/reports/wave-38-1.md#5-prior-work) |
| **550.** | [Exponentially many even chip-firing periods on one graph](self-posed/r150-many-periods-on-one-graph/PROOF.md) | R150 | ⚙️ | - |
| **550.** | [The smallest parallel chip-firing period above a chip threshold](results/graphs-and-algorithms/r159-chip-firing-stabilization/PROOF.md) | R159 | ⚙️ | - |
| **552.** | [One extra colour can multiply recolouring diameter by a linear factor](results/graphs-and-algorithms/wave-33-7-cambie-unbounded-recolouring-jump/PROOF.md) | W33.7 | ⬜ | [✓](review/reports/wave-33-7.md#5-prior-work) |
| **552.** | [Almost every binary shuffle square has many roots](results/enumerative-combinatorics/wave-51-4-datko-pawlik-roots-of-binary-shuffle-squares/PROOF.md) | W51.4 | ⬜ | [✓](review/reports/wave-51-4.md#5-prior-work) |
| **554.** | [Finite Heisenberg growth polynomials in every dimension](results/algebra-and-coding/wave-36-6-finite-heisenberg-spherical-growth/PROOF.md) | W36.6 | ⚙️ | [✓](review/reports/wave-36-6.md#5-prior-work) |
| **554.** | [The exact sign of the rectangle-partition Wronskian](results/enumerative-combinatorics/wave-44-1-partition-wronskian-exact-sign/PROOF.md) | W44.1 | 🟡 | [✓](review/reports/wave-44-1.md#5-prior-work) |
| **554.** | [Exact counts for simultaneous Dyck subsequence avoidance](results/enumerative-combinatorics/wave-55-8-multiple-dyck-subsequence-avoidance/PROOF.md) | W55.8 | ⚙️ | [✓](review/reports/wave-55-8.md#5-prior-work) |
| **554.** | [Algebraic generating functions at every finite pop-stack depth](partials/wave-13-4-all-finite-depth-pop-stack-gf/PROOF.md) | W13.4 | ✅ | [✓](review/reports/wave-13-4.md#5-prior-work) |
| **558.** | [The one-dimensional star discrepancy constant exceeds 0.06659](partials/r164-star-discrepancy-constant/PROOF.md) | R164 | 🖥️ | - |
| **559.** | [A linear Hausdorff dimension bound for low-density Erdős–Kalmár bases](partials/r222-erdos-kalmar-sublevels/PROOF.md) | R222 | ⬜ | [✓](review/reports/r222.md#5-prior-work) |
| **560.** | [Monotone path lengths on any product of simplices are log-concave](results/discrete-geometry-and-tilings/wave-55-1-product-simplex-log-concavity/PROOF.md) | W55.1 | ⬜ | [✓](review/reports/wave-55-1.md#5-prior-work) |
| **561.** | [Inverse theorem for restricted products in biordered groups](self-posed/wave-45-6-biordered-restricted-products/PROOF.md) | W45.6 | ⚙️ | [✓](review/reports/wave-45-6.md#5-prior-work) |
| **561.** | [An exponential saving for half-length cycles in cubic graphs](results/graphs-and-algorithms/wave-44-8-cubic-half-cycle-exponential-saving/PROOF.md) | W44.8 | ⚙️ | [✓](review/reports/wave-44-8.md#5-prior-work) |
| **563.** | [A binary polytope whose Cartesian square saves an inequality](partials/r140-binary-extension-complexity/PROOF.md) | R140 | ⚙️ | - |
| **564.** | [Polynomial-time exact probability of graphical IID degree tuples](self-posed/wave-43-8-weighted-graphical-degree-count/PROOF.md) | W43.8 | ⚙️ | [✓](review/reports/wave-43-8.md#5-prior-work) |
| **565.** | [Random hypergraph matching counts with growing moduli](projects/random-matching-counts-modulo-integers/p14e-growing-moduli.md) | P14e | ⬜ | - |
| **566.** | [Matching counts modulo fixed rings in sparser random hypergraphs](projects/random-matching-counts-modulo-integers/p14d-sparse-inputs.md) | P14d | ⬜ | - |
| **567.** | [The exact finite-grid Jensen stability constants](results/analysis-probability-and-optimization/wave-60-1-exact-jensen-stability-on-finite-grids/PROOF.md) | W60.1 | 🟡 | [✓](review/reports/wave-60-1.md#5-prior-work) |
| **567.** | [Palindromicity and root counterexamples for nested binomials](results/enumerative-combinatorics/wave-57-5-nested-binomial-polynomial-conjectures/PROOF.md) | W57.5 | 🟡 | [✓](review/reports/wave-57-5.md#5-prior-work) |
| **569.** | [The asymptotic clause of Caro–Lauri–Zarb Problem 7](results/graphs-and-algorithms/wave-9-2-degree-monotone-asymptotic-proof/PROOF.md) | W9.2 | ⬜ | [✓](review/reports/wave-9-2.md#5-prior-work) |
| **570.** | [Nested semi-perfect necklaces that fail perfection only at the top](projects/discrepancy-of-digital-and-hybrid-sequences/p15g-semi-perfect-necklaces.md) | P15g | ⚙️ | - |
| **571.** | [All dominant coloring profiles of two-width Ferrers boards](partials/wave-41-2-two-width-ferrers-all-color-profiles/PROOF.md) | W41.2 | ⚙️ | [✓](review/reports/wave-41-2.md#5-prior-work) |
| **572.** | [Strict concavity of the Alzer–Berg Bernstein boundary](self-posed/r166-alzer-berg-boundary/PROOF.md) | R166 | 🖥️ | - |
| **573.** | [Chromatic numbers of circulants with an arithmetic pair of jumps](self-posed/wave-40-3-circulants-arithmetic-pair-chromatic/PROOF.md) | W40.3 | 🖥️ | [✓](review/reports/wave-40-3.md#5-prior-work) |
| **574.** | [The conditional count of invariant sets of Ewens permutations](self-posed/r160-conditional-invariant-set-counts/PROOF.md) | R160 | ⬜ | - |
| **575.** | [The proposed 2n−4 distance-query optimum fails at six vertices](results/graphs-and-algorithms/wave-59-7-tree-diameter-distance-query-optimality-counterexample/PROOF.md) | W59.7 | 🟢 | [✓](review/reports/wave-59-7.md#5-prior-work) |
| **576.** | [Rank-two index coding over every fixed finite field](results/algebra-and-coding/wave-3-1-minrank-two-projective-line/PROOF.md) | W3.1 | 🟡 | [✓](review/reports/wave-3-1.md#5-prior-work) |
| **577.** | [Draft: Infinite conditional endpoint rank in the stationary left Hammersley process](self-posed/r320-left-hammersley/PROOF.md) | R320 | ⚙️ | - |
| **578.** | [Partial draft: The weak Hilbert basis inequality in dimension three](partials/r351-weak-hilbert-basis-three/PROOF.md) | R351 | ⬜ | - |
| **579.** | [Draft: Counterexamples to the Freyer–Henk lattice-translation bound in every dimension at least three](results/discrete-geometry-and-tilings/r368-freyer-henk-translation-counterexamples/PROOF.md) | R368 | ⬜ | - |
| **580.** | [Draft: A sharp many-picks failure equivalent in the secretary problem](self-posed/r369-secretary-many-picks/PROOF.md) | R369 | ⬜ | - |
| **581.** | [Draft: The endpoint of Tenenbaum’s block Behrend criterion](results/number-theory-and-additive/r370-block-behrend-endpoint/PROOF.md) | R370 | ⬜ | - |
| **582.** | [Partial draft: Finite-subset orders in sparse-ray ages](partials/r371-pouzet-age-sparse-rays/PROOF.md) | R371 | ⬜ | - |
| **583.** | [Partial draft: The exponential rate of mixed-integer centerpoint depth](partials/r273-oertel-mixed-centerpoint/PROOF.md) | R273 | ⬜ | - |
| **584.** | [Draft: Undecidability of deterministic multiclass FIFO stability](results/analysis-probability-and-optimization/r372-fifo-stability/PROOF.md) | R372 | ⚙️ | - |
| **585.** | [Draft: Facet counts of binary polytopes from ties in layer encodings](results/discrete-geometry-and-tilings/r373-zero-one-facet-binary-ties/PROOF.md) | R373 | ⬜ | - |
| **586.** | [Draft: Pattern-free split graphs of unbounded rank-width](results/graphs-and-algorithms/r374-pattern-free-rank-width/PROOF.md) | R374 | ⬜ | - |
| **587.** | [Draft: The Erdős–Tenenbaum limit for close coprime factors](results/number-theory-and-additive/r375-close-coprime-factor-limit/PROOF.md) | R375 | ⬜ | - |
| **588.** | [Draft: Uniform finite-size expansion for the circular log-gas structure function](self-posed/r262-log-gas-finite-expansion/PROOF.md) | R262 | ⬜ | - |
| **589.** | [Draft: The dyadic divisor limit for reducible polynomial values](results/number-theory-and-additive/r376-reducible-polynomial-divisors/PROOF.md) | R376 | ⬜ | - |
| **590.** | [Draft: A uniform law at the Erdős–Tenenbaum critical width](results/number-theory-and-additive/r377-critical-divisor-width/PROOF.md) | R377 | ⬜ | - |
| **591.** | [Draft: Stationary heavy traffic for first-buffer-first-served reentrant lines](results/analysis-probability-and-optimization/r380-fbfs-heavy-traffic/PROOF.md) | R380 | ⬜ | - |
| **592.** | [Draft: Finite second moments for the stationary static-priority BAR limit](results/analysis-probability-and-optimization/r383-sbp-bar-finite-second/PROOF.md) | R383 | ⬜ | - |
| **593.** | [Draft: Power blocks in Tenenbaum’s Behrend conjecture](results/number-theory-and-additive/r384-power-block-behrend/PROOF.md) | R384 | ⬜ | - |
| **594.** | [Draft: The Behrend threshold for irrational rotations](results/number-theory-and-additive/r386-rotation-behrend-threshold/PROOF.md) | R386 | ⬜ | - |
| | <a name="t8-strong-specialized-results"></a>**Tier 8. Strong specialized results** (41) | | | |
| **595.** | [Words without adjacent ones in high-rate Reed–Muller cosets](partials/wave-46-2-reed-muller-runlength-high-rate/PROOF.md) | W46.2 | ⬜ | [✓](review/reports/wave-46-2.md#5-prior-work) |
| **596.** | [A power saving for the mean probability of equal permutation orders](self-posed/r163-mean-collision-probability-of-permutation-orders/PROOF.md) | R163 | ⬜ | - |
| **597.** | [A bijection for strong digraphs and cycles of tournaments](bijections-and-methods/wave-10-2-gessel-strong-digraph-cycle-bijection/PROOF.md) | W10.2 | ⚙️ | [✓](review/reports/wave-10-2.md#5-prior-work) |
| **597.** | [A growing number of missing sums under a matching deletion](results/number-theory-and-additive/wave-1-2-ouyang-logarithmic-missing-sums/PROOF.md) | W1.2 | ⬜ | [✓](review/reports/wave-1-2.md#5-prior-work) |
| **597.** | [Every real number is an attainable limiting derangement proportion](results/enumerative-combinatorics/wave-15-3-derangement-proportion-interval/PROOF.md) | W15.3 | ⚙️ | [✓](review/reports/wave-15-3.md#5-prior-work) |
| **600.** | [Disjoint positional additive factors of the integers](results/number-theory-and-additive/wave-36-8-disjoint-positional-additive-factors/PROOF.md) | W36.8 | ⚙️ | [✓](review/reports/wave-36-8.md#5-prior-work) |
| **601.** | [Computing Mahler irrationality exponents above two](bijections-and-methods/r173-computing-mahler-exponents/PROOF.md) | R173 | ⬜ | [✓](review/reports/r173.md#5-prior-work) |
| **602.** | [Sharper bounds for covering a cube with two-direction rooks](partials/r171-two-direction-rook-covers/PROOF.md) | R171 | 🖥️ | - |
| **603.** | [Mellit's ULU = NU: an elementary Bruhat-cell count](bijections-and-methods/wave-34-2-mellit-ulu-nu/PROOF.md) | W34.2 | ⬜ | [✓](review/reports/wave-34-2.md#5-prior-work) |
| **603.** | [The exact spectrum of smooth unit-edge lattice polygons](results/discrete-geometry-and-tilings/wave-47-3-smooth-unit-edge-polygon-spectrum/PROOF.md) | W47.3 | 🖥️ | [✓](review/reports/wave-47-3.md#5-prior-work) |
| **603.** | [Eventual unimodality for iterated pyramids](results/discrete-geometry-and-tilings/wave-55-2-iterated-pyramid-eventual-unimodality/PROOF.md) | W55.2 | ⬜ | [✓](review/reports/wave-55-2.md#5-prior-work) |
| **603.** | [Logarithmically many shattered parts can be necessary](results/posets-and-topology/wave-46-3-shattered-partition-log-lower-bound/PROOF.md) | W46.3 | ⬜ | [✓](review/reports/wave-46-3.md#5-prior-work) |
| **603.** | [The exact worst boundary-box ratio for order polytopes](results/posets-and-topology/wave-47-2-order-polytope-boundary-box-ratio/PROOF.md) | W47.2 | ⬜ | [✓](review/reports/wave-47-2.md#5-prior-work) |
| **608.** | [Exact real-budget accumulation games for three, four, or five surviving locations](results/analysis-probability-and-optimization/r548-ruckle-accumulation-fixed/PROOF.md) | R548 | ⬜ | [✓](review/reports/r548.md#5-prior-work) |
| **609.** | [Ramsey numbers for even cycles with unequal leaf counts](partials/r167-unequal-leaf-counts/PROOF.md) | R167 | ⬜ | - |
| **610.** | [Four coplanar points are optimal in ambient dimension four](projects/coplanarity-on-smooth-manifolds/p13b-dimension-four.md) | P13b | ⚙️ | [✓](review/reports/r176.md#5-prior-work) |
| **611.** | [A simplex–matrix bijection for the classical parking-function polytope](bijections-and-methods/wave-7-4-parking-function-simplex-matrix-bijection/PROOF.md) | W7.4 | ⬜ | [✓](review/reports/wave-7-4.md#5-prior-work) |
| **612.** | [Signed Poisson estimates for fixed points and forbidden adjacencies](self-posed/wave-41-1-bounded-degree-adjacency-joint-law/PROOF.md) | W41.1 | ⬜ | [✓](review/reports/wave-41-1.md#5-prior-work) |
| **613.** | [Laudone’s penultimate-singleton inequality at every size](results/enumerative-combinatorics/r177-laudones-inequality/PROOF.md) | R177 | 🖥️ | - |
| **614.** | [Regular polygons in centered polygonal grids](results/discrete-geometry-and-tilings/wave-52-6-centered-n-gon-regular-subpolygons/PROOF.md) | W52.6 | ⬜ | [✓](review/reports/wave-52-6.md#5-prior-work) |
| **615.** | [Representative map spanning trees are NP-hard for triangular regions](results/graphs-and-algorithms/wave-15-6-representative-map-spanning-trees/PROOF.md) | W15.6 | ⬜ | [✓](review/reports/wave-15-6.md#5-prior-work) |
| **616.** | [Positive alternating prefixes are strongly NP-complete](results/graphs-and-algorithms/wave-43-2-positive-alternating-prefixes/PROOF.md) | W43.2 | ⚙️ | [✓](review/reports/wave-43-2.md#5-prior-work) |
| **617.** | [Classifying irreducible exact covering systems of length pqr](self-posed/r169-irreducible-coverings/PROOF.md) | R169 | ⚙️ | - |
| **618.** | [Generating totally balanced hypergraphs by reverse nest elimination](bijections-and-methods/wave-55-5-generating-totally-balanced-hypergraphs/PROOF.md) | W55.5 | ⚙️ | [✓](review/reports/wave-55-5.md#5-prior-work) |
| **619.** | [Positivity tests for weighted Ehrhart series in corank one](partials/r174-weighted-ehrhart-series/PROOF.md) | R174 | ⚙️ | - |
| **620.** | [Convex subgraphs inherit a medico vertex](results/graphs-and-algorithms/wave-22-7-convex-subgraphs-of-kmedian-graphs/PROOF.md) | W22.7 | ✅ | [✓](review/reports/wave-22-7.md#5-prior-work) |
| **621.** | [Exact tree (t,r)-broadcast domination beyond path decompositions](results/graphs-and-algorithms/wave-33-3-tree-broadcast-domination-profiles/PROOF.md) | W33.3 | ⚙️ | [✓](review/reports/wave-33-3.md#5-prior-work) |
| **621.** | [Stock conditions, supercell rounding and bridge criteria](projects/colorful-convex-partitions/21-remainder-closure.md) | P1e | ⚙️ | [✓](review/reports/p1e.md#5-prior-work) |
| **621.** | [Positivity for structured short-circuit and cocircuit families](projects/speyer-g-polynomial-and-panzer-n2/structured-short-circuit/README.md) | P2f | ⚙️ | [✓](review/reports/p2f.md#5-prior-work) |
| **624.** | [Intersections containing groups of close translates](partials/r168-groups-of-close-translates/PROOF.md) | R168 | ⬜ | - |
| **625.** | [A bounded poset with more negative Cartan eigenvalues](results/posets-and-topology/wave-37-1-cartan-inertia-negative-majority/PROOF.md) | W37.1 | 🖥️ | [✓](review/reports/wave-37-1.md#5-prior-work) |
| **626.** | [Quartic benchmark: bound 88 and structural exclusion](projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-loopless-88-and-eight-cycles.md) | P3e | ⚙️ | [✓](review/reports/p3e.md#5-prior-work) |
| **627.** | [The higher-dimensional Sylvester convex-position asymptotic](results/discrete-geometry-and-tilings/r321-barany-convex-position/PROOF.md) | R321 | ⬜ | [✓](review/reports/r321.md#5-prior-work) |
| **628.** | [Draft: Spherical limit shapes for isotropic Poisson cells with many facets](results/discrete-geometry-and-tilings/r322-bonnet-poisson-cells/PROOF.md) | R322 | ⬜ | - |
| **629.** | [Draft: Sharp integral comparisons for nonnegative positive-definite functions](results/analysis-probability-and-optimization/r323-doubly-positive-intervals/PROOF.md) | R323 | ⬜ | - |
| **630.** | [Draft: Averages and Gaussian fluctuations of coefficient norms of random polynomial products](results/analysis-probability-and-optimization/r324-montgomery-vorhauer-product-norms/PROOF.md) | R324 | ⬜ | - |
| **631.** | [Draft: Extracting paths by embedding-preserving MSO interpretations](results/graphs-and-algorithms/r381-lopez-path-interpretation/PROOF.md) | R381 | ⬜ | - |
| **632.** | [Draft: Tverberg numbers in point-separable convexity spaces](results/discrete-geometry-and-tilings/r275-tverberg-s3/PROOF.md) | R275 | ⬜ | - |
| **633.** | [Draft: The mixed Fourier concentration threshold for pairs of norm balls](self-posed/r387-mixed-fourier-concentration/PROOF.md) | R387 | ⬜ | - |
| **634.** | [Partial draft: Eventual adjacent-horizon decrease of i.i.d. prophet ratios for capacities two through ten](partials/r389-adjacent-prophet/PROOF.md) | R389 | 🖥️ | - |
| **635.** | [Draft: Limit laws for prime factors near their rank](results/number-theory-and-additive/r396-ordered-prime-windows/PROOF.md) | R396 | ⬜ | - |
| | <a name="t9-substantial-contributions"></a>**Tier 9. Substantial contributions** (56) | | | |
| **636.** | [Xu–Yan Problem 5.8 has a negative answer](results/algebra-and-coding/wave-50-3-xu-yan-t-eight-squares/PROOF.md) | W50.3 | 🟢 | [✓](review/reports/wave-50-3.md#5-prior-work) |
| **636.** | [The robust line-graph inequality fails, minimally at five vertices](results/graphs-and-algorithms/wave-51-5-bacso-patkos-tuza-vizer-robust-line-graph/PROOF.md) | W51.5 | 🟡 | [✓](review/reports/wave-51-5.md#5-prior-work) |
| **638.** | [Gaussian convex-hull intersection probabilities in the plane and space](partials/wave-59-6-planar-gaussian-radon-concavity/PROOF.md) | W59.6 | 🖥️ | [✓](review/reports/wave-59-6.md#5-prior-work) |
| **638.** | [Sublinear doubly resolving sets for folded hypercubes](partials/wave-16-8-folded-cube-doubly-resolving/PROOF.md) | W16.8 | ⚙️ | [✓](review/reports/wave-16-8.md#5-prior-work) |
| **640.** | [The local parameter of the folded cube has order n²⁄³](partials/r175-local-folded-cube-parameter/PROOF.md) | R175 | ⬜ | - |
| **641.** | [The sharp exponential rate of the two-path Manhattan determinant](partials/wave-43-6-manhattan-determinant-entropy/PROOF.md) | W43.6 | ⚙️ | [✓](review/reports/wave-43-6.md#5-prior-work) |
| **641.** | [The exact shortest length of a 4-permutation-avoiding word](results/enumerative-combinatorics/wave-42-5-four-permutation-avoiding-words/PROOF.md) | W42.5 | ⚙️ | [✓](review/reports/wave-42-5.md#5-prior-work) |
| **641.** | [A sublinear grid coloring avoiding two constant diagonals](partials/wave-46-5-grid-no-equal-diagonals/PROOF.md) | W46.5 | ⬜ | [✓](review/reports/wave-46-5.md#5-prior-work) |
| **644.** | [Counterexamples to joint position-number extremality](results/graphs-and-algorithms/wave-41-3-sparse-general-monophonic-position/PROOF.md) | W41.3 | 🟡 | [✓](review/reports/wave-41-3.md#5-prior-work) |
| **644.** | [Exact planar line-cover numbers: dodecahedron 9, icosahedron 15](results/discrete-geometry-and-tilings/wave-58-3-platonic-line-cover-numbers/PROOF.md) | W58.3 | 🖥️ | [✓](review/reports/wave-58-3.md#5-prior-work) |
| **644.** | [Exact constants for fractional-part and nearest-integer sums](results/number-theory-and-additive/wave-37-3-weighted-fractional-and-nearest-sums/PROOF.md) | W37.3 | ⚙️ | [✓](review/reports/wave-37-3.md#5-prior-work) |
| **647.** | [A logarithmic gain for avoiding affine and linear flats in grids](partials/r178-avoiding-flats-in-grids/PROOF.md) | R178 | ⬜ | - |
| **648.** | [Prescribing iterated conditional tail means with an entire MGF](results/analysis-probability-and-optimization/wave-37-4-prescribed-conditional-tail-means/PROOF.md) | W37.4 | ⬜ | [✓](review/reports/wave-37-4.md#5-prior-work) |
| **648.** | [Covariance and concentration of powers in random words](results/analysis-probability-and-optimization/wave-44-4-covariance-of-word-powers/PROOF.md) | W44.4 | ⬜ | [✓](review/reports/wave-44-4.md#5-prior-work) |
| **648.** | [Domatically perfect three-dimensional path grids](partials/wave-54-3-3d-domatically-perfect-grids/PROOF.md) | W54.3 | 🖥️ | [✓](review/reports/wave-54-3.md#5-prior-work) |
| **648.** | [Sharp convergence rates for asymmetric Stengle interval problems](self-posed/wave-28-6-sharp-stengle-rates-asymmetric-odd-boundaries/PROOF.md) | W28.6 | ⬜ | [✓](review/reports/wave-28-6.md#5-prior-work) |
| **652.** | [Testing sharpness of the Grundy total domination degree bound](results/graphs-and-algorithms/wave-26-6-sharp-grundy-total-degree-bound/PROOF.md) | W26.6 | ⚙️ | [✓](review/reports/wave-26-6.md#5-prior-work) |
| **653.** | [A determinant formula for words without repeated bigrams](results/enumerative-combinatorics/wave-41-6-bigram-trail-determinant/PROOF.md) | W41.6 | ⚙️ | [✓](review/reports/wave-41-6.md#5-prior-work) |
| **654.** | [A p-adic limit for normalized Fourier permanents at prime powers](self-posed/wave-48-5-cyclic-fourier-permanent-padic/PROOF.md) | W48.5 | ⚙️ | [✓](review/reports/wave-48-5.md#5-prior-work) |
| **654.** | [No finite-period Gaussian Ehrhart rule for odd-denominator squares](self-posed/wave-47-7-gaussian-square-no-finite-period/PROOF.md) | W47.7 | ⚙️ | [✓](review/reports/wave-47-7.md#5-prior-work) |
| **656.** | [Balanced gamma vectors for graded posets with few levels](partials/r179-balanced-gamma-vectors-of-graded-posets/PROOF.md) | R179 | ⬜ | - |
| **657.** | [One-pass near-optimal packing of disjoint subsequences](self-posed/wave-48-1-disjoint-subsequence-quantitative/PROOF.md) | W48.1 | ⬜ | [✓](review/reports/wave-48-1.md#5-prior-work) |
| **658.** | [The Archer–Laudone factor-of-three period equivalence is false](results/enumerative-combinatorics/wave-33-1-archer-laudone-fundamental-period/PROOF.md) | W33.1 | ✅ | [✓](review/reports/wave-33-1.md#5-prior-work) |
| **658.** | [Exact dyadic row maxima of Stern polynomials at positive arguments](results/number-theory-and-additive/wave-13-7-stern-polynomial-row-maxima/PROOF.md) | W13.7 | ⚙️ | [✓](review/reports/wave-13-7.md#5-prior-work) |
| **658.** | [Which long diagonals force concurrence in a projective cube?](results/discrete-geometry-and-tilings/wave-45-7-cube-diagonal-concurrence/PROOF.md) | W45.7 | ⚙️ | [✓](review/reports/wave-45-7.md#5-prior-work) |
| **661.** | [A fixed symmetric power determines the permutation’s cycle type](self-posed/wave-29-5-recovering-permutation-cycles-from-symmetric-powers/PROOF.md) | W29.5 | ⬜ | [✓](review/reports/wave-29-5.md#5-prior-work) |
| **661.** | [Balancing signs enlarges mixed sumsets of same-step progressions](self-posed/wave-26-2-two-progressions-mixed-fold-monotonicity/PROOF.md) | W26.2 | ⚙️ | [✓](review/reports/wave-26-2.md#5-prior-work) |
| **663.** | [Divisor words and gaps between ultrafriable integers](partials/r180-divisor-words/PROOF.md) | R180 | ⬜ | - |
| **664.** | [A uniform asymptotic for ordered edge-disjoint Cayley trees](partials/wave-43-5-disjoint-cayley-trees-uniform-asymptotics/PROOF.md) | W43.5 | ⚙️ | [✓](review/reports/wave-43-5.md#5-prior-work) |
| **664.** | [Poisson windows for each fixed cycle rank in square-box percolation](partials/wave-47-8-percolation-fixed-cycle-rank-poisson/PROOF.md) | W47.8 | ⬜ | [✓](review/reports/wave-47-8.md#5-prior-work) |
| **664.** | [D-finiteness changes at four identical compressed turns](self-posed/wave-36-2-grid-path-four-turns/PROOF.md) | W36.2 | ⚙️ | [✓](review/reports/wave-36-2.md#5-prior-work) |
| **664.** | [Minimum volume and second-dilation bounds for empty simplices](self-posed/wave-51-8-empty-simplex-second-dilate-minimum/PROOF.md) | W51.8 | ⚙️ | [✓](review/reports/wave-51-8.md#5-prior-work) |
| **668.** | [The exact clumsy free packing number of every L-polyomino](results/discrete-geometry-and-tilings/wave-52-2-finite-free-l-classification/PROOF.md) | W52.2 | 🖥️ | [✓](review/reports/wave-52-2.md#5-prior-work) |
| **668.** | [The exact clumsy free packing number of every T-polyomino](results/discrete-geometry-and-tilings/wave-52-3-finite-free-t-classification/PROOF.md) | W52.3 | 🖥️ | [✓](review/reports/wave-52-3.md#5-prior-work) |
| **670.** | [Real stability for layered posets with overlapping matching gaps](partials/r181-matching-gaps-in-layered-posets/PROOF.md) | R181 | ⚙️ | - |
| **671.** | [The XOR-quotient orbit diverges exactly for even divisors](results/number-theory-and-additive/wave-60-4-xor-quotient-dynamics/PROOF.md) | W60.4 | ✅ | [✓](review/reports/wave-60-4.md#5-prior-work) |
| **671.** | [Exact minimum cyclic-swap distance in near-linear time](bijections-and-methods/wave-35-4-circular-adjacent-swap-distance/PROOF.md) | W35.4 | ⚙️ | [✓](review/reports/wave-35-4.md#5-prior-work) |
| **671.** | [Face numbers of comb order polytopes by iterated pyramids](bijections-and-methods/wave-45-1-comb-order-polytope-face-lattice/PROOF.md) | W45.1 | ⬜ | [✓](review/reports/wave-45-1.md#5-prior-work) |
| **674.** | [Letac’s question for short progressions with one distant point](partials/r183-letac-an-isolated-point/PROOF.md) | R183 | 🖥️ | - |
| **675.** | [Uniform asymptotics for the linear tail of random LIS length](results/enumerative-combinatorics/wave-12-8-linear-lis-tail/PROOF.md) | W12.8 | ⬜ | [✓](review/reports/wave-12-8.md#5-prior-work) |
| **675.** | [A uniform Hankel positivity window for long forbidden patterns](partials/wave-6-3-stieltjes-positivity-long-patterns/PROOF.md) | W6.3 | ⚙️ | [✓](review/reports/wave-6-3.md#5-prior-work) |
| **675.** | [The largest caterpillar in a uniform unlabelled tree](partials/wave-47-6-caterpillar-deletion-crt/PROOF.md) | W47.6 | ⚙️ | [✓](review/reports/wave-47-6.md#5-prior-work) |
| **675.** | [Robust chromatic numbers with prescribed factor values](results/graphs-and-algorithms/wave-56-6-robust-chromatic-prescribed-unions/PROOF.md) | W56.6 | ⚙️ | [✓](review/reports/wave-56-6.md#5-prior-work) |
| **675.** | [The smallest missing fringe subtree in a uniform unordered tree](self-posed/wave-46-6-universal-fringe-coverage-unordered-trees/PROOF.md) | W46.6 | ⚙️ | [✓](review/reports/wave-46-6.md#5-prior-work) |
| **680.** | [Asymptotics for seaweeds of fixed index or fixed defect](partials/r182-seaweed-tails/PROOF.md) | R182 | ⬜ | - |
| **681.** | [The greedy one-common-bit sequence is a permutation](results/enumerative-combinatorics/wave-60-2-one-common-bit-greedy-permutation/PROOF.md) | W60.2 | ⬜ | [✓](review/reports/wave-60-2.md#5-prior-work) |
| **682.** | [Centrally symmetric three-polytope types without stationary volume product](results/discrete-geometry-and-tilings/r350-kuperberg-mahler-critical-points/PROOF.md) | R350 | ⬜ | [✓](review/reports/r350.md#5-prior-work) |
| **683.** | [Draft: An online batch strategy with optimal long-run cost](results/analysis-probability-and-optimization/r361-online-batch-clearing/PROOF.md) | R361 | ⬜ | - |
| **684.** | [Partial draft: Tight BAR data need not determine stability or state-space collapse](partials/r378-bar-separation/PROOF.md) | R378 | ⬜ | - |
| **685.** | [Partial draft: The first nonpositive Taylor coefficient at fixed factor count and total exponent](partials/r379-hall-positive-run/PROOF.md) | R379 | ⬜ | - |
| **686.** | [Draft: Green superlevels can lose linear accessibility in every dimension above two](results/analysis-probability-and-optimization/r382-lewis-linear-accessibility/PROOF.md) | R382 | ⬜ | - |
| **687.** | [Draft: Arbitrarily slow unbounded treewidth in permutation classes](results/enumerative-combinatorics/r385-opler-permutation-treewidth/PROOF.md) | R385 | ⬜ | - |
| **688.** | [Partial draft: A one-sided Turán bound on complex curves and nonspanning on rectifiable arcs](partials/r390-turan-arbitrary-arcs/PROOF.md) | R390 | ⬜ | - |
| **689.** | [Partial draft: Many divisors with no pairwise-coprime consecutive triple](partials/r391-coprime-triple-avoidance/PROOF.md) | R391 | ⬜ | - |
| **690.** | [Partial draft: Long blocks of pairwise-coprime consecutive divisors](partials/r393-coprime-divisor-runs/PROOF.md) | R393 | ⬜ | - |
| **691.** | [Draft: Joint fluctuations of Erdős’s prime and divisor congruence chains](results/number-theory-and-additive/r397-congruence-chain-phases/PROOF.md) | R397 | ⬜ | - |
| | <a name="t10-solid-scoped-contributions"></a>**Tier 10. Solid scoped contributions** (24) | | | |
| **692.** | [Stronger obstructions for divisor-word witnesses](partials/wave-60-8-mo372973-divisor-word-growth/PROOF.md) | W60.8 | ⬜ | [✓](review/reports/wave-60-8.md#5-prior-work) |
| **693.** | [Four inputs do not determine the domatic-game union invariants](results/graphs-and-algorithms/wave-54-5-domatic-union-invariants/PROOF.md) | W54.5 | 🟡 | [✓](review/reports/wave-54-5.md#5-prior-work) |
| **693.** | [Convex polyomino projections do not determine rook polynomials](results/enumerative-combinatorics/wave-34-8-rook-polynomial-projections/PROOF.md) | W34.8 | 🟡 | [✓](review/reports/wave-34-8.md#5-prior-work) |
| **693.** | [The specified dodecahedral tiling of Euclidean space is impossible](bijections-and-methods/wave-55-4-dodecahedral-tiling-spherical-remetricization/PROOF.md) | W55.4 | ⬜ | [✓](review/reports/wave-55-4.md#5-prior-work) |
| **696.** | [A direct statistic for the middle two Springer deformations](bijections-and-methods/wave-13-2-springer-parity-deformations/PROOF.md) | W13.2 | ⬜ | [✓](review/reports/wave-13-2.md#5-prior-work) |
| **696.** | [Exact track algorithms for restricted permutations](bijections-and-methods/wave-35-3-restricted-permutations-track-algorithms/PROOF.md) | W35.3 | ⚙️ | [✓](review/reports/wave-35-3.md#5-prior-work) |
| **696.** | [Every lattice of height at most three has a left-linear NCI construction](self-posed/wave-40-2-height-three-lattices-left-linear-nci/PROOF.md) | W40.2 | ⚙️ | [✓](review/reports/wave-40-2.md#5-prior-work) |
| **699.** | [Weak-outerstring independent set is W\[1\]-hard in the number of holes](partials/wave-16-3-weak-outerstring-hole-hardness/PROOF.md) | W16.3 | ⚙️ | [✓](review/reports/wave-16-3.md#5-prior-work) |
| **699.** | [The one-hole classification for weights on an arithmetic progression](results/number-theory-and-additive/wave-48-7-consecutive-weight-spectra/PROOF.md) | W48.7 | 🟡 | [✓](review/reports/wave-48-7.md#5-prior-work) |
| **699.** | [Descent rationality for finitely based proper Catalan-word classes](results/enumerative-combinatorics/wave-11-bp-catalan-descent-panel/PROOF.md) | W11.B' | ⬜ | [✓](review/reports/wave-11-bp.md#5-prior-work) |
| **699.** | [The first three binary nice-position conjectures](results/enumerative-combinatorics/wave-50-4-binary-clustered-nice-position-counts/PROOF.md) | W50.4 | ⚙️ | [✓](review/reports/wave-50-4.md#5-prior-work) |
| **703.** | [Loss of positivity after dividing a difference of Gaussian products](results/enumerative-combinatorics/wave-44-3-gaussian-quotient-counterexamples/PROOF.md) | W44.3 | 🟢 | [✓](review/reports/wave-44-3.md#5-prior-work) |
| **704.** | [Local complexity of triangle-seeded Ammann–Beenker iterates](results/discrete-geometry-and-tilings/wave-53-5-ammann-beenker-uniform-flc/PROOF.md) | W53.5 | ⬜ | [✓](review/reports/wave-53-5.md#5-prior-work) |
| **704.** | [The exact extremizers for Cayley completion and Cayley edit distance](results/graphs-and-algorithms/wave-17-3-cayley-completion-extremizers/PROOF.md) | W17.3 | 🟡 | [✓](review/reports/wave-17-3.md#5-prior-work) |
| **704.** | [Superpolynomially many inputs in balanced upper-set recursion](results/posets-and-topology/wave-42-3-balanced-poset-memoization/PROOF.md) | W42.3 | ⬜ | [✓](review/reports/wave-42-3.md#5-prior-work) |
| **704.** | [A polynomial whose unit-distance graph has chromatic number four](results/graphs-and-algorithms/wave-43-3-four-chromatic-polynomial-curve/PROOF.md) | W43.3 | 🖥️ | [✓](review/reports/wave-43-3.md#5-prior-work) |
| **708.** | [Counting unlabeled graphs without complementary neighborhoods](results/graphs-and-algorithms/wave-10-1-gessel-noncomplementary-unlabeled/PROOF.md) | W10.1 | ⚙️ | [✓](review/reports/wave-10-1.md#5-prior-work) |
| **708.** | [The exact lattice-point spectrum of a rotated integer-side square](results/discrete-geometry-and-tilings/wave-46-4-rotated-square-lattice-spectrum/PROOF.md) | W46.4 | ⚙️ | [✓](review/reports/wave-46-4.md#5-prior-work) |
| **710.** | [Inverse-Gray sequence graphs are planar with treewidth at most three](self-posed/wave-57-6-inverse-gray-sequence-graph-planarity/PROOF.md) | W57.6 | ⚙️ | [✓](review/reports/wave-57-6.md#5-prior-work) |
| **710.** | [Toroidal ribbon height parity is controlled by Fourier twists](self-posed/wave-49-6-toroidal-ribbon-height-parity/PROOF.md) | W49.6 | ⚙️ | [✓](review/reports/wave-49-6.md#5-prior-work) |
| **712.** | [Letac’s three-point problem with smaller reduced gap four](partials/r184-letac-three-points/PROOF.md) | R184 | 🖥️ | - |
| **713.** | [Draft: Finite-variable model minimality without counting](results/posets-and-topology/r336-weinstein-k-smallness/PROOF.md) | R336 | ⬜ | - |
| **714.** | [Draft: MSO cannot recognize extension of two circular orders](results/posets-and-topology/r337-courcelle-cyclic-orders/PROOF.md) | R337 | ⬜ | - |
| **715.** | [Draft: The Strebel sign functional on the area Bergman space](results/analysis-probability-and-optimization/r388-strebel-sign-functional/PROOF.md) | R388 | 🖥️ | - |
| | <a name="t11-specialized-completions-and-partials"></a>**Tier 11. Specialized completions and partials** (29) | | | |
| **716.** | [Noncomplete graphs with all prescribed neighborhood color classes](results/graphs-and-algorithms/wave-46-1-neighborhood-color-class/PROOF.md) | W46.1 | 🟡 | [✓](review/reports/wave-46-1.md#5-prior-work) |
| **717.** | [A domination bound for identifying codes beyond trees](results/graphs-and-algorithms/wave-24-5-identifying-codes-bipartite-domination/PROOF.md) | W24.5 | ⚙️ | [✓](review/reports/wave-24-5.md#5-prior-work) |
| **718.** | [Up to seven vertices per substitution template](partials/wave-2-4-directed-p4-seven-templates/PROOF.md) | W2.4 | 🖥️ | [✓](review/reports/wave-2-4.md#5-prior-work) |
| **718.** | [Sharp cycle-parity growth at a fixed weak-dual leaf count](partials/wave-54-4-weak-dual-leaf-cycle-ratios/PROOF.md) | W54.4 | ⬜ | [✓](review/reports/wave-54-4.md#5-prior-work) |
| **718.** | [Linear modulus error for semimagic permutation length](partials/wave-54-1-semimagic-quadratic-modulus-error/PROOF.md) | W54.1 | ⚙️ | [✓](review/reports/wave-54-1.md#5-prior-work) |
| **721.** | [The exact extremizers of prime-field subset parity bias](self-posed/wave-45-4-parity-bias-exact-extremizers/PROOF.md) | W45.4 | ⬜ | [✓](review/reports/wave-45-4.md#5-prior-work) |
| **722.** | [A uniform triangular prism needs five integer coordinates](results/discrete-geometry-and-tilings/wave-52-8-uniform-triangular-prism-minimum-dimension/PROOF.md) | W52.8 | ✅ | [✓](review/reports/wave-52-8.md#5-prior-work) |
| **723.** | [Which graded sets admit a symmetric interval enumerator?](results/posets-and-topology/wave-53-8-schur-positive-interval-posets/PROOF.md) | W53.8 | ⬜ | [✓](review/reports/wave-53-8.md#5-prior-work) |
| **724.** | [The sharp fixed-size error for two-sided permutation-subset orbits](results/enumerative-combinatorics/wave-13-6-two-sided-permutation-orbit-asymptotics/PROOF.md) | W13.6 | ⬜ | [✓](review/reports/wave-13-6.md#5-prior-work) |
| **724.** | [Mean crossword rook counts through intermediate density](results/enumerative-combinatorics/wave-32-2-sparse-crossword-rooks-supercritical/PROOF.md) | W32.2 | 🖥️ | [✓](review/reports/wave-32-2.md#5-prior-work) |
| **724.** | [Exact enumeration and growth of binary simultaneous cores](results/enumerative-combinatorics/wave-46-7-dyadic-simultaneous-core-counts/PROOF.md) | W46.7 | ⚙️ | [✓](review/reports/wave-46-7.md#5-prior-work) |
| **727.** | [A limiting density for Wiesner’s pair-labelled graphs](partials/r185-pair-labelled-graphs/PROOF.md) | R185 | ⬜ | - |
| **728.** | [Crown gamma vectors cannot be face vectors of flag complexes](results/posets-and-topology/wave-17-6-crown-gamma-complex-obstruction/PROOF.md) | W17.6 | 🟡 | [✓](review/reports/wave-17-6.md#5-prior-work) |
| **728.** | [Order 12 for every size in Burcroff–Defant Question 7.1](results/graphs-and-algorithms/wave-54-2-strong-avoidance-order-12/PROOF.md) | W54.2 | ⚙️ | [✓](review/reports/wave-54-2.md#5-prior-work) |
| **728.** | [A sharper first-moment exponent for LIS multiplicity](results/enumerative-combinatorics/wave-37-2-lis-multiplicity-upper-exponent/PROOF.md) | W37.2 | ⬜ | [✓](review/reports/wave-37-2.md#5-prior-work) |
| **731.** | [A curvature criterion for the discrete quantitative Helly problem](projects/quantitative-helly-numbers/p9e-curvature.md) | P9e | ⬜ | - |
| **732.** | [Permuted square dot products over rings and the exact field threshold](results/number-theory-and-additive/wave-48-6-permuted-squares-all-residues/PROOF.md) | W48.6 | 🖥️ | [✓](review/reports/wave-48-6.md#5-prior-work) |
| **732.** | [Minimum-swap grouping is NP-complete with one scattered symbol](self-posed/wave-47-5-grouping-one-scattered-symbol/PROOF.md) | W47.5 | ⚙️ | [✓](review/reports/wave-47-5.md#5-prior-work) |
| **734.** | [Nonrepetitive coloring polynomials for trees of diameter at most five](partials/wave-12-3-nonrepetitive-diameter-five/PROOF.md) | W12.3 | ⚙️ | [✓](review/reports/wave-12-3.md#5-prior-work) |
| **735.** | [Crowding vanishing and the size-excess-two top coefficient](projects/speyer-g-polynomial-and-panzer-n2/proofs/crowding.md) | P2k | ⚙️ | [✓](review/reports/p2k.md#5-prior-work) |
| **735.** | [Composite graded fillers and prime-carry congruences](projects/sarkozy-sos-problem-7-1/mixed-sign-composite-graded-fillers.md) | P3f | ⚙️ | [✓](review/reports/p3f.md#5-prior-work) |
| **737.** | [A quadratic-time recurrence for alternating doubled multisets](results/enumerative-combinatorics/wave-33-8-strict-alternating-doubled-multisets/PROOF.md) | W33.8 | ⚙️ | [✓](review/reports/wave-33-8.md#5-prior-work) |
| **737.** | [A faster exact recursion for parity-alternating 321- and 123-avoiders](results/enumerative-combinatorics/wave-43-7-parity-alternating-321-avoiders/PROOF.md) | W43.7 | ⚙️ | [✓](review/reports/wave-43-7.md#5-prior-work) |
| **739.** | [A lower bound of two ninths for de Bruijn–Erdős words](partials/r187-subsequence-covers-by-words/PROOF.md) | R187 | ⬜ | - |
| **740.** | [Two-ray, line-color and interface proof tools](projects/speyer-g-polynomial-and-panzer-n2/exact-tools/README.md) | P2i | ⚙️ | [✓](review/reports/p2i.md#5-prior-work) |
| **740.** | [Binary rank-seven quintic in specified triangle patterns](projects/speyer-g-polynomial-and-panzer-n2/rank-seven-conditional/README.md) | P2j | 🖥️ | [✓](review/reports/p2j.md#5-prior-work) |
| **742.** | [Draft: The asymptotic norm of polynomial extension from an incircle to a triangle](results/analysis-probability-and-optimization/r342-revesz-incircle/PROOF.md) | R342 | ⬜ | - |
| **743.** | [Draft: The Sobolev threshold for radial differences of intersection bodies](self-posed/r347-gardner-sobolev-intersection-threshold/PROOF.md) | R347 | ⬜ | - |
| **744.** | [Partial draft: A fixed-factor saving for integer Tverberg numbers in the many-part limit](self-posed/r274-integer-tverberg-leading/PROOF.md) | R274 | ⬜ | - |
| | <a name="t12-focused-refinements"></a>**Tier 12. Focused refinements** (28) | | | |
| **745.** | [A formal-power-series proof of de Bruijn's Stirling coefficient identity](bijections-and-methods/wave-9-1-gessel-de-bruijn-formal-proof/PROOF.md) | W9.1 | ⚙️ | [✓](review/reports/wave-9-1.md#5-prior-work) |
| **746.** | [A noninductive proof of the unique-disjointness rectangle bound](bijections-and-methods/wave-10-6-unique-disjointness-noninductive/PROOF.md) | W10.6 | ⚙️ | [✓](review/reports/wave-10-6.md#5-prior-work) |
| **746.** | [An involutive proof of the two-antichain proper-merging formula](bijections-and-methods/wave-13-1-antichain-merging-involution/PROOF.md) | W13.1 | ⬜ | [✓](review/reports/wave-13-1.md#5-prior-work) |
| **746.** | [Three explicit descent-preserving bijections for Catalan words](bijections-and-methods/wave-11-g-catalan-2018-descent-bijections/PROOF.md) | W11.G | ⚙️ | [✓](review/reports/wave-11-g.md#5-prior-work) |
| **746.** | [Lattice polygons as lattice points in double pyramids](bijections-and-methods/wave-52-7-polygon-lattice-double-pyramids/PROOF.md) | W52.7 | ⚙️ | [✓](review/reports/wave-52-7.md#5-prior-work) |
| **750.** | [Exact p-adic image probability under two subgroup constraints](results/algebra-and-coding/wave-53-4-sato-haar-matrix-subgroups/PROOF.md) | W53.4 | ⚙️ | [✓](review/reports/wave-53-4.md#5-prior-work) |
| **750.** | [The pointwise sign of the odd-power cosine convolution](results/analysis-probability-and-optimization/wave-34-4-discrete-cosine-convolution-sign/PROOF.md) | W34.4 | ⚙️ | [✓](review/reports/wave-34-4.md#5-prior-work) |
| **752.** | [Periodic mixtures for every rectangular rotation coding](partials/wave-55-7-rectangle-coding-periodic-mixtures/PROOF.md) | W55.7 | ⚙️ | [✓](review/reports/wave-55-7.md#5-prior-work) |
| **752.** | [Short exchanges for even extremal path partitions](partials/wave-16-7-even-extremal-path-partitions/PROOF.md) | W16.7 | ⬜ | [✓](review/reports/wave-16-7.md#5-prior-work) |
| **752.** | [Sharp linear bounds for equilateral subgroups of geodesic tori](partials/wave-14-7-equilateral-torus-subgroups/PROOF.md) | W14.7 | ⚙️ | [✓](review/reports/wave-14-7.md#5-prior-work) |
| **755.** | [Exposed weight fibers: positivity is equivalent to being a join](partials/wave-15-4-weighted-ehrhart-exposed-fibers/PROOF.md) | W15.4 | ⚙️ | [✓](review/reports/wave-15-4.md#5-prior-work) |
| **755.** | [Non-D-finiteness for weighted (4321,4231)-avoiding involutions](results/enumerative-combinatorics/wave-20-4-involutions-4321-4231-non-d-finite/PROOF.md) | W20.4 | ⬜ | [✓](review/reports/wave-20-4.md#5-prior-work) |
| **757.** | [Pair-labelled graphs with small local nonedge matchings](partials/wave-49-4-pair-labelled-graph-edge-bounds/PROOF.md) | W49.4 | ⚙️ | [✓](review/reports/wave-49-4.md#5-prior-work) |
| **757.** | [A 4/3 obstruction to multiplicative equitable coloring](partials/wave-18-2-equitable-block-graph-four-thirds/PROOF.md) | W18.2 | ⚙️ | [✓](review/reports/wave-18-2.md#5-prior-work) |
| **759.** | [The full fixed-point law of a nearly increasing permutation](self-posed/wave-31-6-near-increasing-fixed-point-law/PROOF.md) | W31.6 | ⚙️ | [✓](review/reports/wave-31-6.md#5-prior-work) |
| **759.** | [Strongly balanced graphs of logarithmic girth at fixed sparse density](self-posed/wave-48-3-many-strongly-balanced-graphs/PROOF.md) | W48.3 | ⬜ | [✓](review/reports/wave-48-3.md#5-prior-work) |
| **759.** | [A sharp count and parity correction for reverse-complement windows](self-posed/wave-49-3-reverse-complement-window-probability/PROOF.md) | W49.3 | ⬜ | [✓](review/reports/wave-49-3.md#5-prior-work) |
| **759.** | [The constant 1/8 for 321-avoiding two-level alpha-comb extensions](results/enumerative-combinatorics/wave-32-5-alpha-comb-two-level-321-asymptotic/PROOF.md) | W32.5 | ⚙️ | [✓](review/reports/wave-32-5.md#5-prior-work) |
| **763.** | [The Hopkins–Weiler hill inequality: when it is strict](results/graphs-and-algorithms/wave-5-5-poset-hill-strictness/PROOF.md) | W5.5 | ⚙️ | [✓](review/reports/wave-5-5.md#5-prior-work) |
| **763.** | [Generating functions and roots of semipermutation Eulerian numbers](results/enumerative-combinatorics/wave-37-8-semipermutation-eulerian-transform/PROOF.md) | W37.8 | ⚙️ | [✓](review/reports/wave-37-8.md#5-prior-work) |
| **763.** | [A direct formula for XOR triples of upper binary intervals](results/number-theory-and-additive/wave-44-2-dyadic-xor-interval-correlation/PROOF.md) | W44.2 | ⬜ | [✓](review/reports/wave-44-2.md#5-prior-work) |
| **766.** | [A linear lower bound for the word version of de Bruijn–Erdős](partials/wave-35-6-de-bruijn-erdos-for-words-linear/PROOF.md) | W35.6 | ⬜ | [✓](review/reports/wave-35-6.md#5-prior-work) |
| **766.** | [Dense unlabelled graphs with a prescribed number of components](partials/wave-48-4-dense-unlabelled-graphs-components/PROOF.md) | W48.4 | ⚙️ | [✓](review/reports/wave-48-4.md#5-prior-work) |
| **766.** | [Sharp certificate and atlas tradeoffs for product posets](partials/wave-17-4-poset-grid-atlas-tradeoff/PROOF.md) | W17.4 | ⚙️ | [✓](review/reports/wave-17-4.md#5-prior-work) |
| **769.** | [A period-two atom of length twelve (in fact, a pair)](partials/wave-12-2-fundamental-period-two-counterexample/PROOF.md) | W12.2 | 🟡 | [✓](review/reports/wave-12-2.md#5-prior-work) |
| **770.** | [The extremal and near-extremal cross-exact-one pairs](self-posed/wave-34-5-cross-one-extremizers/PROOF.md) | W34.5 | ⚙️ | [✓](review/reports/wave-34-5.md#5-prior-work) |
| **770.** | [The first correction for grid permutations preserving no adjacency](self-posed/wave-60-3-directed-grid-overlap-sharp-asymptotics/PROOF.md) | W60.3 | ⚙️ | [✓](review/reports/wave-60-3.md#5-prior-work) |
| **772.** | [Partial draft: A smaller LP-relative bound for heterogeneous unit-density online knapsack](partials/r392-unit-density-stochastic-knapsack/PROOF.md) | R392 | ⬜ | - |
| | <a name="t13-narrow-exact-results"></a>**Tier 13. Narrow exact results** (16) | | | |
| **773.** | [Bounded signed displacement admits no higher R-match](results/enumerative-combinatorics/wave-10-7-signed-displacement-no-pop-match/PROOF.md) | W10.7 | ⚙️ | [✓](review/reports/wave-10-7.md#5-prior-work) |
| **773.** | [An exact two-rank formula for the number of odd descent-set counts](results/enumerative-combinatorics/wave-34-3-descent-set-odd-count/PROOF.md) | W34.3 | ⚙️ | [✓](review/reports/wave-34-3.md#5-prior-work) |
| **773.** | [The asymptotic for doubly alternating permutations](results/enumerative-combinatorics/wave-34-7-doubly-alternating-asymptotic/PROOF.md) | W34.7 | ⚙️ | [✓](review/reports/wave-34-7.md#5-prior-work) |
| **776.** | [The domination number of C(269;1,12) is 56](results/graphs-and-algorithms/wave-49-8-circulant-jump12-exact-on-4-mod-5/PROOF.md) | W49.8 | 🖥️ | [✓](review/reports/wave-49-8.md#5-prior-work) |
| **776.** | [The exact multiset dimension of height-four king strips](results/graphs-and-algorithms/wave-52-5-king-strips-height-four/PROOF.md) | W52.5 | 🖥️ | [✓](review/reports/wave-52-5.md#5-prior-work) |
| **776.** | [A circulant that stays nonsingular after any vertex deletion](results/graphs-and-algorithms/wave-35-7-adjacency-determinant-every-vertex/PROOF.md) | W35.7 | ⚙️ | [✓](review/reports/wave-35-7.md#5-prior-work) |
| **779.** | [Counting fixed points of the double fundamental bijection](partials/r188-double-fundamental-bijection/PROOF.md) | R188 | ⚙️ | - |
| **780.** | [No single poset pattern counts marked ternary compositions](results/enumerative-combinatorics/wave-10-8-ternary-composition-levels-no-pop/PROOF.md) | W10.8 | ⬜ | [✓](review/reports/wave-10-8.md#5-prior-work) |
| **781.** | [Closed-form local multiset dimension of bare theta graphs](results/graphs-and-algorithms/wave-52-4-bicyclic-local-multiset/PROOF.md) | W52.4 | 🖥️ | [✓](review/reports/wave-52-4.md#5-prior-work) |
| **781.** | [Minimizing bipartite list-edge-coloring counts by opposite nesting](self-posed/wave-58-2-oppositely-nested-vertex-palettes/PROOF.md) | W58.2 | ⬜ | [✓](review/reports/wave-58-2.md#5-prior-work) |
| **783.** | [An exact recurrence for Williams's cyclic edge labels](results/enumerative-combinatorics/wave-53-2-williams-cyclic-labelings/PROOF.md) | W53.2 | ⚙️ | [✓](review/reports/wave-53-2.md#5-prior-work) |
| **783.** | [The four-record enumerator of alternating permutations](results/enumerative-combinatorics/wave-56-1-four-records-on-alternating-permutations/PROOF.md) | W56.1 | ⚙️ | [✓](review/reports/wave-56-1.md#5-prior-work) |
| **783.** | [Balanced binary arrays: asymptotic with its first correction](results/enumerative-combinatorics/wave-12-7-six-column-margins/PROOF.md) | W12.7 | ⚙️ | [✓](review/reports/wave-12-7.md#5-prior-work) |
| **783.** | [Mean counts of 132 and 312 patterns in (12;1→3)-avoiders](results/enumerative-combinatorics/wave-51-1-fu-yang-arrow-avoider-triple-series/PROOF.md) | W51.1 | ⚙️ | [✓](review/reports/wave-51-1.md#5-prior-work) |
| **787.** | [Which composition ideals have the same subword enumerator?](self-posed/wave-32-1-composition-ideal-enumerator-classification/PROOF.md) | W32.1 | ⚙️ | [✓](review/reports/wave-32-1.md#5-prior-work) |
| **788.** | [Partial draft: A factor-six Newman inequality and the sharp diffuse-spectrum limit](partials/r394-newman-muntz-constant/PROOF.md) | R394 | ⬜ | - |
| | <a name="t14-companions-and-limited-advances"></a>**Tier 14. Companions and limited advances** (18) | | | |
| **789.** | [Barriers to local repair](projects/colorful-convex-partitions/19-characteristic-barrier.md) | P1f | 🖥️ | [✓](review/reports/p1f.md#5-prior-work) |
| **790.** | [Granvik's odd-column row sums have sixteen or seventeen zeros](results/number-theory-and-additive/wave-57-7-granvik-odd-row-sums/PROOF.md) | W57.7 | ⬜ | [✓](review/reports/wave-57-7.md#5-prior-work) |
| **790.** | [Signed Eulerian subgraphs of two directed Hamiltonian cycles](partials/wave-6-5-hamiltonian-eulerian-exact-mean/PROOF.md) | W6.5 | ⚙️ | [✓](review/reports/wave-6-5.md#5-prior-work) |
| **790.** | [Finite extremal obstructions for the distinguishing index](partials/wave-49-7-distinguishing-index-extremal-core/PROOF.md) | W49.7 | 🖥️ | [✓](review/reports/wave-49-7.md#5-prior-work) |
| **793.** | [Exact enumeration of the size-five equal-line-sum triangular arrays](results/enumerative-combinatorics/wave-12-5-triangular-arrays-exact/PROOF.md) | W12.5 | ⚙️ | [✓](review/reports/wave-12-5.md#5-prior-work) |
| **793.** | [Complex minimum semidefinite rank 15 for the STS(9) incidence graph](results/graphs-and-algorithms/wave-32-8-deaett-hall-affine-plane-minimum-rank/PROOF.md) | W32.8 | ⚙️ | [✓](review/reports/wave-32-8.md#5-prior-work) |
| **793.** | [The common points of many pencils of lines](results/discrete-geometry-and-tilings/wave-47-1-common-points-of-pencils/PROOF.md) | W47.1 | ⬜ | [✓](review/reports/wave-47-1.md#5-prior-work) |
| **796.** | [The maximum letter at position j of the least necklace rotation](bijections-and-methods/wave-44-7-necklace-fixed-max-position/PROOF.md) | W44.7 | ⚙️ | [✓](review/reports/wave-44-7.md#5-prior-work) |
| **796.** | [The dyadic block formula and the A078121 row identity](bijections-and-methods/wave-50-1-non-squashing-dyadic-row-polynomials/PROOF.md) | W50.1 | ⚙️ | [✓](review/reports/wave-50-1.md#5-prior-work) |
| **796.** | [Real-rooted order polytopes of layered posets with matching gaps](partials/wave-7-7-graded-poset-matching-gaps-real-roots/PROOF.md) | W7.7 | ⬜ | [✓](review/reports/wave-7-7.md#5-prior-work) |
| **796.** | [Sparse exact-size homology sectors on the square torus](results/posets-and-topology/wave-47-4-sparse-homology-sectors-of-torus/PROOF.md) | W47.4 | ⬜ | [✓](review/reports/wave-47-4.md#5-prior-work) |
| **800.** | [The sharp four-special-direction threshold over prime-power fields](self-posed/wave-20-5-four-special-directions-prime-powers/PROOF.md) | W20.5 | 🖥️ | [✓](review/reports/wave-20-5.md#5-prior-work) |
| **800.** | [Finite-size reversal in the Mallows fixed-point curve](self-posed/wave-49-5-mallows-odd-finite-nonmonotonicity/PROOF.md) | W49.5 | ⬜ | [✓](review/reports/wave-49-5.md#5-prior-work) |
| **802.** | [Complete finite matroid replays](projects/speyer-g-polynomial-and-panzer-n2/finite/AUDIT.md) | P2l | 🖥️ | [✓](review/reports/p2l.md#5-prior-work) |
| **802.** | [Quartic finite lifts, protected fillers and repair obstructions](projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-universal-clean-lift.md) | P3g | 🖥️ | [✓](review/reports/p3g.md#5-prior-work) |
| **804.** | [Integral diagonal forms for powers of the shifted ribbon transition](self-posed/wave-39-3-ribbon-transition-integral-powers/PROOF.md) | W39.3 | ⚙️ | [✓](review/reports/wave-39-3.md#5-prior-work) |
| **804.** | [The V-poset product has nonnegative integer coefficients](partials/wave-4-7-v-poset-general-positivity/PROOF.md) | W4.7 | ⚙️ | [✓](review/reports/wave-4-7.md#5-prior-work) |
| **806.** | [Verifying split-graph hardness for connected vertex orderings](results/graphs-and-algorithms/wave-41-7-sweepout-counting-hardness/PROOF.md) | W41.7 | ⚙️ | [✓](review/reports/wave-41-7.md#5-prior-work) |
<!-- generated:ranking:end -->

---

### Results by field

Each field covers both collections, including project chapters, partial results and follow-ups.

<!-- generated:fields:begin -->
| Field | Results | Methods | Partials | Self-posed | Project groups | Total |
|---|---:|---:|---:|---:|---:|---:|
| [**Permutations, Words & Enumeration**](results/enumerative-combinatorics/README.md) | 67 | 7 | 10 | 15 | 1 | **100** |
| [**Graphs, Algorithms & Games**](results/graphs-and-algorithms/README.md) | 80 | 2 | 28 | 9 | 11 | **130** |
| [**Discrete Geometry & Tilings**](results/discrete-geometry-and-tilings/README.md) | 77 | 3 | 13 | 10 | 35 | **138** |
| [**Posets, Set Systems & Topology**](results/posets-and-topology/README.md) | 39 | 3 | 12 | 4 | 28 | **86** |
| [**Number Theory & Additive Combinatorics**](results/number-theory-and-additive/README.md) | 58 | 1 | 21 | 5 | 19 | **104** |
| [**Algebra & Coding**](results/algebra-and-coding/README.md) | 24 | 1 | 9 | 7 | 11 | **52** |
| [**Analysis, Probability & Optimization**](results/analysis-probability-and-optimization/README.md) | 130 | 0 | 17 | 11 | 38 | **196** |
| **Total** | 475 | 17 | 110 | 61 | 143 | **806** |
<!-- generated:fields:end -->

---

### Project ranking

Project titles open the full chapter lists. The final column links to the leading proof. See [the project comparisons](projects/README.md) for the reasoning behind the order.

<!-- generated:projects:begin -->
| Project | ID | Chapters | Highest rank |
|---|---|---:|---:|
| **1.** [**Monotone subsequences of walks**](projects/monotone-subsequences-of-walks/README.md) | [P5](projects/monotone-subsequences-of-walks/README.md) | 7 | [P5a](projects/monotone-subsequences-of-walks/p5a-centered-walks.md) (#3) |
| **2.** [**Fractional Brownian persistence and conditioning**](projects/fractional-brownian-persistence-and-conditioning/README.md) | [P4](projects/fractional-brownian-persistence-and-conditioning/README.md) | 11 | [P4a](projects/fractional-brownian-persistence-and-conditioning/p4a-one-sided-survival.md) (#34) |
| **3.** [**Random convex hulls: variance and asymptotic expansions**](projects/random-convex-hulls/README.md) | [P19](projects/random-convex-hulls/README.md) | 5 | [R191](results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md) (#6) |
| **4.** [**Linear extensions and order polytopes**](projects/linear-extensions-and-order-polytopes/README.md) | [P6](projects/linear-extensions-and-order-polytopes/README.md) | 10 | [P6a](projects/linear-extensions-and-order-polytopes/p6a-extremal-rates.md) (#25) |
| **5.** [**Random sandpiles and Smith laws**](projects/random-sandpiles-and-smith-laws/README.md) | [P8](projects/random-sandpiles-and-smith-laws/README.md) | 5 | [P8a](projects/random-sandpiles-and-smith-laws/p8a-connectivity-window.md) (#56) |
| **5.** [**Brownian ranks and first passage**](projects/brownian-ranks-and-first-passage/README.md) | [P10](projects/brownian-ranks-and-first-passage/README.md) | 8 | [P10a](projects/brownian-ranks-and-first-passage/p10a-laggard.md) (#42) |
| **7.** [**Input-queued switches: scheduling and heavy traffic**](projects/input-queued-switches/README.md) | [P18](projects/input-queued-switches/README.md) | 2 | [R223](results/analysis-probability-and-optimization/r223-input-switch-optimal-scaling/PROOF.md) (#65) |
| **8.** [**Monadic NIP: orbit growth, ages, reducts and MSO**](projects/monadic-nip-orbits/README.md) | [P25](projects/monadic-nip-orbits/README.md) | 4 | [P25a](projects/monadic-nip-orbits/EXPONENTIAL.md) (#22) |
| **9.** [**Extremal booksize**](projects/extremal-booksize/README.md) | [P7](projects/extremal-booksize/README.md) | 9 | [P7a](projects/extremal-booksize/p7a-linear-deficit.md) (#67) |
| **10.** [**Busemann–Petty section geometry and rigidity**](projects/busemann-petty-section-rigidity/README.md) | [P31](projects/busemann-petty-section-rigidity/README.md) | 5 | [P31a](projects/busemann-petty-section-rigidity/FIFTH.md) (#97) |
| **11.** [**Excursions in random Eulerian circuits**](projects/eulerian-circuit-excursions/README.md) | [P30](projects/eulerian-circuit-excursions/README.md) | 2 | [P30a](projects/eulerian-circuit-excursions/TORI.md) (#103) |
| **12.** [**Convex floating-body rigidity at one cut**](projects/convex-floating-body-rigidity/README.md) | [P29](projects/convex-floating-body-rigidity/README.md) | 2 | [P29a](projects/convex-floating-body-rigidity/UNIFORM.md) (#53) |
| **13.** [**Beurling closure and proper converting multipliers**](projects/beurling-closure-and-multipliers/README.md) | [P28](projects/beurling-closure-and-multipliers/README.md) | 2 | [P28a](projects/beurling-closure-and-multipliers/CLOSURE.md) (#79) |
| **14.** [**Cameron’s orbit-algebra questions**](projects/cameron-orbit-algebras/README.md) | [P27](projects/cameron-orbit-algebras/README.md) | 2 | [P27a](projects/cameron-orbit-algebras/PRIME-FORMS.md) (#57) |
| **15.** [**Rigidity and middle stresses with bounded missing faces**](projects/rigidity-and-middle-stresses/README.md) | [P26](projects/rigidity-and-middle-stresses/README.md) | 2 | [P26a](projects/rigidity-and-middle-stresses/RIGIDITY.md) (#26) |
| **16.** [**Agreement subtrees of random binary trees**](projects/agreement-subtrees/README.md) | [P23](projects/agreement-subtrees/README.md) | 2 | [R212](results/analysis-probability-and-optimization/r212-uniform-binary-agreement-subtrees/PROOF.md) (#63) |
| **17.** [**Route quality and total length in geometric networks**](projects/geometric-network-efficiency/README.md) | [P22](projects/geometric-network-efficiency/README.md) | 3 | [P22a](projects/geometric-network-efficiency/stretch-length/PROOF.md) (#199) |
| **18.** [**Prime supports and deletion thresholds**](projects/prime-supports-and-deletion-thresholds/README.md) | [P16](projects/prime-supports-and-deletion-thresholds/README.md) | 2 | [P16a](projects/prime-supports-and-deletion-thresholds/p16a-prime-supports.md) (#29) |
| **18.** [**Discrepancy of digital and hybrid sequences**](projects/discrepancy-of-digital-and-hybrid-sequences/README.md) | [P15](projects/discrepancy-of-digital-and-hybrid-sequences/README.md) | 7 | [P15c](projects/discrepancy-of-digital-and-hybrid-sequences/p15c-discrepancy-lower-bounds.md) (#69) |
| **20.** [**Well-quasi-ordered graph ages**](projects/wqo-graph-ages/README.md) | [P21](projects/wqo-graph-ages/README.md) | 2 | [P21a](projects/wqo-graph-ages/profiles/PROOF.md) (#185) |
| **21.** [**Named points and countable completions**](projects/named-points-countable-completions/README.md) | [P24](projects/named-points-countable-completions/README.md) | 2 | [P24b](projects/named-points-countable-completions/pouzet-countable-completion/PROOF.md) (#228) |
| **22.** [**Sárközy–Sós representation counts**](projects/sarkozy-sos-problem-7-1/README.md) | [P3](projects/sarkozy-sos-problem-7-1/README.md) | 7 | [P3a](projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) (#123) |
| **23.** [**Divisors in intervals**](projects/divisors-in-intervals/README.md) | [P11](projects/divisors-in-intervals/README.md) | 4 | [P11a](projects/divisors-in-intervals/p11a-eleven-divisors.md) (#84) |
| **23.** [**Quantitative Helly numbers**](projects/quantitative-helly-numbers/README.md) | [P9](projects/quantitative-helly-numbers/README.md) | 5 | [P9a](projects/quantitative-helly-numbers/p9a-uniform-bound.md) (#81) |
| **25.** [**Joint queue lengths and fluid limits in cyclic polling**](projects/cyclic-polling-laws/README.md) | [P20](projects/cyclic-polling-laws/README.md) | 2 | [P20b](projects/cyclic-polling-laws/renewal-large-switchovers/PROOF.md) (#219) |
| **26.** [**Random polynomial critical points**](projects/random-polynomial-critical-points/README.md) | [P12](projects/random-polynomial-critical-points/README.md) | 2 | [P12a](projects/random-polynomial-critical-points/p12a-root-pairing.md) (#167) |
| **27.** [**Random matching counts modulo integers**](projects/random-matching-counts-modulo-integers/README.md) | [P14](projects/random-matching-counts-modulo-integers/README.md) | 5 | [P14a](projects/random-matching-counts-modulo-integers/p14a-matching-residues.md) (#269) |
| **27.** [**Colorful convex partitions**](projects/colorful-convex-partitions/README.md) | [P1](projects/colorful-convex-partitions/README.md) | 7 | [P1a](projects/colorful-convex-partitions/02-prime-groups.md) (#263) |
| **29.** [**Speyer coefficients and Panzer identities**](projects/speyer-g-polynomial-and-panzer-n2/README.md) | [P2](projects/speyer-g-polynomial-and-panzer-n2/README.md) | 11 | [P2a](projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md) (#290) |
| **30.** [**High dimensional Poisson cells**](projects/high-dimensional-poisson-cells/README.md) | [P17](projects/high-dimensional-poisson-cells/README.md) | 3 | [P17a](projects/high-dimensional-poisson-cells/p17a-zero-cell.md) (#342) |
| **30.** [**Coplanarity on smooth manifolds**](projects/coplanarity-on-smooth-manifolds/README.md) | [P13](projects/coplanarity-on-smooth-manifolds/README.md) | 3 | [P13a](projects/coplanarity-on-smooth-manifolds/p13a-six-points.md) (#310) |
<!-- generated:projects:end -->

---

### Review status

**Literature and novelty**

<!-- generated:review-status:begin -->
**638 of 806** ranked contributions have a linked novelty assessment, including **20 of the top 20**. **168** have no linked assessment.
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
