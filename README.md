# kiwi-math-slopdrop

A curated, carefully pruned public release of AI-assisted proposed proofs, counterexamples, bijections, and partial theorems — primarily in discrete mathematics, enumerative combinatorics, discrete geometry, and adjacent areas.

Maintained by **Adrián Vázquez** ([`@aadrianvv`](https://github.com/aadrianvv)).

**[All results by rank](#all-results-by-rank) | [Results by field](#results-by-field) | [Projects](#project-ranking) | [Review status](#review-status) | [Detailed ranking](integration/RANKING.md)**

> [!IMPORTANT]
> **These are proposed proofs.** **263 ranked contributions** have repository AI review reports. The other **188** await review, including **19 of the top 20**. Repository review is separate from peer review and [Lean verification](formalization/SCOPES.md).
>
> Counterexamples, gap reports, earlier references and formalization contributions are welcome.

---

## Release Overview

**451 ranked contributions** comprise **346 standalone entries** and **105 chapters** in **17 projects**.

<!-- generated:overview:begin -->
<table>
<thead>
<tr><th rowspan="2" align="left">Collection</th><th colspan="3">Catalog entries</th><th rowspan="2">Ranked</th></tr>
<tr><th>Original<br>by GPT-6.2</th><th>Added<br>by Astra 6.3</th><th>Total</th></tr>
</thead>
<tbody>
<tr><td><a href="#project-ranking"><b>Deep multi-theorem projects</b></a></td><td align="right">3</td><td align="right">14</td><td align="right"><b>17</b></td><td align="right">105</td></tr>
<tr><td><a href="results/README.md"><b>Results on externally posed problems</b></a></td><td align="right">151</td><td align="right">49</td><td align="right"><b>200</b></td><td align="right">200</td></tr>
<tr><td><a href="bijections-and-methods/README.md"><b>Requested proofs, bijections and algorithms</b></a></td><td align="right">16</td><td align="right">1</td><td align="right"><b>17</b></td><td align="right">17</td></tr>
<tr><td><a href="partials/README.md"><b>Partial theorems</b></a></td><td align="right">42</td><td align="right">41</td><td align="right"><b>83</b></td><td align="right">83</td></tr>
<tr><td><a href="self-posed/README.md"><b>Self-posed follow-ups</b></a></td><td align="right">31</td><td align="right">15</td><td align="right"><b>46</b></td><td align="right">46</td></tr>
<tr><td><a href="#all-results-by-rank"><b>Total</b></a></td><td align="right">243</td><td align="right">120</td><td align="right"><b>363</b></td><td align="right">451</td></tr>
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
<tr><td><a href="#t1-signature-results">1.&nbsp;Signature&nbsp;results</a></td><td align="right"><b>10</b></td><td align="right">10</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><a href="#t2-landmark-results">2.&nbsp;Landmark&nbsp;results</a></td><td align="right"><b>10</b></td><td align="right">9</td><td align="right">0</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="#t3-distinguished-results">3.&nbsp;Distinguished&nbsp;results</a></td><td align="right"><b>25</b></td><td align="right">24</td><td align="right">0</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="#t4-flagships">4.&nbsp;Flagships</a></td><td align="right"><b>52</b></td><td align="right">44</td><td align="right">1</td><td align="right">0</td><td align="right">7</td></tr>
<tr><td><a href="#t5-major-advances">5.&nbsp;Major&nbsp;advances</a></td><td align="right"><b>73</b></td><td align="right">53</td><td align="right">3</td><td align="right">0</td><td align="right">17</td></tr>
<tr><td><a href="#t6-strong-general-results">6.&nbsp;Strong&nbsp;general&nbsp;results</a></td><td align="right"><b>64</b></td><td align="right">44</td><td align="right">2</td><td align="right">2</td><td align="right">16</td></tr>
<tr><td><a href="#t7-strong-scoped-advances">7.&nbsp;Strong&nbsp;scoped&nbsp;advances</a></td><td align="right"><b>32</b></td><td align="right">23</td><td align="right">6</td><td align="right">1</td><td align="right">2</td></tr>
<tr><td><a href="#t8-strong-specialized-results">8.&nbsp;Strong&nbsp;specialized&nbsp;results</a></td><td align="right"><b>31</b></td><td align="right">30</td><td align="right">0</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="#t9-substantial-contributions">9.&nbsp;Substantial&nbsp;contributions</a></td><td align="right"><b>46</b></td><td align="right">41</td><td align="right">2</td><td align="right">1</td><td align="right">2</td></tr>
<tr><td><a href="#t10-solid-scoped-contributions">10.&nbsp;Solid&nbsp;scoped&nbsp;contributions</a></td><td align="right"><b>21</b></td><td align="right">16</td><td align="right">4</td><td align="right">1</td><td align="right">0</td></tr>
<tr><td><a href="#t11-specialized-completions-and-partials">11.&nbsp;Specialized&nbsp;completions&nbsp;and&nbsp;partials</a></td><td align="right"><b>26</b></td><td align="right">23</td><td align="right">2</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="#t12-focused-refinements">12.&nbsp;Focused&nbsp;refinements</a></td><td align="right"><b>28</b></td><td align="right">27</td><td align="right">1</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><a href="#t13-narrow-exact-results">13.&nbsp;Narrow&nbsp;exact&nbsp;results</a></td><td align="right"><b>15</b></td><td align="right">15</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><a href="#t14-companions-and-limited-advances">14.&nbsp;Companions&nbsp;and&nbsp;limited&nbsp;advances</a></td><td align="right"><b>18</b></td><td align="right">18</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><b>Total</b></td><td align="right"><b>451</b></td><td align="right">377</td><td align="right">21</td><td align="right">5</td><td align="right">48</td></tr>
</tbody>
</table>
<!-- generated:rank-bands:end -->

### Reading the tables

**Status** describes the proof of the ranked claim. Badges on unreviewed drafts are provisional.

- ⬜ Written proof without bundled checks — ⚙️ Written proof with supplementary checks — 🖥️ A proof step relies on computation or a certificate
- 🟡 Partial Lean 4 — 🟢 Partial Lean 4 with computer checks completing the argument — ✅ Full Lean 4 coverage

**✓** links to a completed review. A dash means the review is pending. [Original computation roles](review/computation-roles.tsv) | [Additional computation roles](integration/computation-roles.tsv)

**IDs** follow the original codes for waves (W3.7), audits (A.C3) and project chapters (P5a). New standalone contributions use R codes. Tied results share a rank, as in 1, 2, 2, 4. [Ranking and scope notes](integration/RANKING.md) | [Full data](integration/ranking.tsv)

---

### All results by rank

<!-- generated:ranking:begin -->
| # | Result | ID | Status | ✓ |
|---:|:---|:---:|:---:|:---:|
| | <a name="t1-signature-results"></a>**Tier 1. Signature results** (10) | | | |
| **1.** | [Sharp log powers for increasing subsequences in centered walks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/logarithms.md) | P5a | ⬜ | - |
| **2.** | [Asymptotics for graphical partitions and dominance probabilities](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/partitions/PROOF.md) | R007 | ⚙️ | - |
| **2.** | [The Ahlswede–Cai–Zhang constant union conjecture and equality cases](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/acz/PROOF.md) | R011 | 🖥️ | - |
| **4.** | [A leading constant for real-root avoidance in iid Kac polynomials](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/kac-iid/PROOF.md) | R033 | ⬜ | - |
| **4.** | [Valtr’s large-hole conjecture in even dimensions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/holes/valtr.md) | R052 | ⬜ | - |
| **6.** | [A disproof of the Molchan–Khokhlov persistence conjecture](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/IFBM.md) | P4b | ⬜ | - |
| **6.** | [A universal subsequence exponent for walks with fixed covariance](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/universality.md) | P5d | ⬜ | - |
| **8.** | [Growth exponents in Erdős 983(ii) on prime supports](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/support/PROOF.md) | P16a | ⬜ | - |
| **9.** | [A power-saving asymptotic for one-sided fractional Brownian survival](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/FBM.md) | P4a | ⬜ | - |
| **10.** | [Sharp rates for linear extension counts at every comparability density](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/entropy.md) | P6a | ⬜ | - |
| | <a name="t2-landmark-results"></a>**Tier 2. Landmark results** (10) | | | |
| **11.** | [Strict dimension bounds for monotone sets of planar Brownian motion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/planar-upper.md) | P5e | ⬜ | - |
| **11.** | [The sandpile group law at the random graph connectivity threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/window.md) | P8a | ⚙️ | - |
| **13.** | [Scaling limits for Brownian rank persistence and leadership](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/ranks.md) | P10c | ⬜ | - |
| **14.** | [Star discrepancy lower bounds for digital nets in every fixed base](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/netlower/general.md) | P15c | ⬜ | - |
| **14.** | [The Brownian laggard exponent has a larger constant than predicted](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/laggard/laggard.md) | P10a | 🖥️ | - |
| **16.** | [The Erdős–Rothschild book problem with a linear edge deficit](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/deficit/PROOF.md) | P7a | ⬜ | - |
| **17.** | [Extra cube vertices in random spans down to codimension two](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cubespan/PROOF.md) | R042 | ⬜ | - |
| **18.** | [Fishburn–Trotter extremizers with linearly many comparable pairs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/sparse.md) | P6c | ⚙️ | - |
| **18.** | [A leading constant for Gaussian Kac polynomials with no real roots](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/kac/PROOF.md) | R031 | ⬜ | - |
| **20.** | [Every period sequence is realized by a convex rational polytope](results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md) | W3.7 | ✅ | [✓](review/reports/wave-3-7.md) |
| | <a name="t3-distinguished-results"></a>**Tier 3. Distinguished results** (25) | | | |
| **21.** | [A uniform bound for quantitative lattice Helly numbers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/all.md) | P9a | ⬜ | - |
| **21.** | [Ford’s interval-divisor conjecture fails at eleven divisors](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ford/PROOF.md) | P11a | ⬜ | - |
| **23.** | [Prescribing Ehrhart coefficient fluctuations and face indices together](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/ehrhart/PROOF.md) | R001 | ⚙️ | - |
| **24.** | [Sárközy–Sós 7.1 on constant weighted representation counts](projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) | P3a | ✅ | [✓](review/reports/p3a.md) |
| **25.** | [Joint Smith laws when the last isolated vertex disappears](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/hitting.md) | P8b | ⚙️ | - |
| **25.** | [Relative asymptotics for both extremes of linear extension counts](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/polynomial.md) | P6b | ⚙️ | - |
| **27.** | [Three continuous walks contradict Mendonça’s subsequence prediction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/fine.md) | P5b | ⬜ | - |
| **28.** | [The Sylow 2-subgroup of a random bipartite sandpile group](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/PROOF.md) | P8d | ⚙️ | - |
| **28.** | [Endpoint asymptotics for three fractional Brownian arcsine laws](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/arcsine.md) | P4e | ⬜ | - |
| **30.** | [Pairing roots and critical points of Weyl and random matrix polynomials](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/weyl/PROOF.md) | P12a | ⬜ | - |
| **31.** | [Non-Gaussian fluctuations of complex Ginibre critical points](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/weyl/ginibre.md) | P12b | ⬜ | - |
| **32.** | [The survival exponent for avoiding a high-dimensional orthant](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/rare.md) | P10d | ⬜ | - |
| **32.** | [A fractional Brownian meander for discrete and continuous barriers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/meander.md) | P4c | ⬜ | - |
| **34.** | [Counting integers with a fixed number of divisors in long intervals](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ford/order.md) | P11b | ⬜ | - |
| **35.** | [A subsequence limit law for recursive separable permutations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ultra/limit.md) | P5g | ⬜ | - |
| **35.** | [Zero-count variance of order n² log n in the equal-degree Li–Wei model](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/liwei/harmonic.md) | R037 | ⬜ | - |
| **37.** | [How many edge additions decorrelate a random sandpile group?](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/refresh.md) | P8c | ⚙️ | - |
| **37.** | [Inversions of diffusing particles violate the predicted scaling law](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/inversions/inversion.md) | P10g | ⬜ | - |
| **39.** | [A larger lower bound for gaps between sums of two squares](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/squares/PROOF.md) | R078 | ⚙️ | - |
| **40.** | [Fractional Brownian excursions and the density near an absorbing wall](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/wall.md) | P4d | ⬜ | - |
| **41.** | [The Brownian sheet constant in strong Bruhat comparability](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/bruhat/PROOF.md) | R034 | ⬜ | - |
| **42.** | [Sharp asymptotics for the number of distinct period sets of words](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/periods/PROOF.md) | R106 | ⚙️ | - |
| **43.** | [Increasing subsequence growth in the Pemantle–Peres walk](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ultra/ultra.md) | P5f | 🖥️ | - |
| **43.** | [The first reversal of Brownian particle order in large populations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/inversions/reversal.md) | P10h | ⬜ | - |
| **45.** | [The first transitions in the Erdős–Rothschild booksize problem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/transitions/PROOF.md) | P7b | ⬜ | - |
| | <a name="t4-flagships"></a>**Tier 4. Flagships** (52) | | | |
| **46.** | [Prime-group colorful partition theorem](projects/colorful-convex-partitions/02-prime-groups.md) | P1a | 🟡 | [✓](review/reports/p1a.md) |
| **47.** | [An entropy formula linking minimum booksize to induced matchings](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/patterns/PROOF.md) | P7c | ⚙️ | - |
| **47.** | [Square-root growth just above the Erdős book threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/threshold/PROOF.md) | P7d | 🖥️ | - |
| **49.** | [The residue law for perfect matching counts in random hypergraphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/PROOF.md) | P14a | ⚙️ | - |
| **50.** | [The permanent of a random bipartite graph is uniform modulo 3](results/algebra-and-coding/wave-10-3-random-bipartite-permanent-mod-3/PROOF.md) | W10.3 | ✅ | [✓](review/reports/wave-10-3.md) |
| **51.** | [Balanced repetitions minimize the sum of absolute inner products](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/frames/PROOF.md) | R045 | ⬜ | - |
| **52.** | [Pach–Tardos cross-intersection extremizers for large alphabets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/agreements/PROOF.md) | R061 | ⚙️ | - |
| **53.** | [Uniform cycle asymptotics over all nontrivial descent sets](results/enumerative-combinatorics/wave-50-8-elizalde-troyka-uniform-cycle-descents/PROOF.md) | W50.8 | ✅ | [✓](review/reports/wave-50-8.md) |
| **53.** | [The 213-to-123 rewrite on Young-diagram transversals is confluent](results/enumerative-combinatorics/wave-41-4-stankova-213-123-confluence/PROOF.md) | W41.4 | ✅ | [✓](review/reports/wave-41-4.md) |
| **55.** | [Higher integration lowers the Brownian persistence exponent](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/order.md) | P4h | ⬜ | - |
| **55.** | [The time of the maximum of a fractional Brownian bridge](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/bridge.md) | P4g | ⬜ | - |
| **55.** | [Two-sided survival for fractional Brownian motion and its integral](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/bilateral.md) | P4f | ⬜ | - |
| **58.** | [Speyer’s quadratic coefficient in every rank](projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md) | P2a | ✅ | [✓](review/reports/p2a.md) |
| **59.** | [Equality cases and stability in Edwards’ book bound](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/regular/STABILITY.md) | P7f | ⚙️ | - |
| **60.** | [Heavy-traffic fluctuations of fixed-choice supermarket queues](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/queues/PROOF.md) | R040 | ⬜ | - |
| **60.** | [Poisson extremes on the inner boundary of a planar random walk](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/boundary/PROOF.md) | R035 | ⬜ | - |
| **62.** | [Jumps in minimum booksize above higher Turán thresholds](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/turanjump/PROOF.md) | P7e | ⬜ | - |
| **62.** | [Exact uniform cutset thresholds in truncated Boolean lattices](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cutsets/PROOF.md) | R041 | ⬜ | - |
| **64.** | [Six coplanar points on smooth manifolds in dimension five](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/extremal/six.md) | P13a | ⚙️ | - |
| **65.** | [Transcendence of the limiting probability of an unbordered word](results/enumerative-combinatorics/wave-44-5-unbordered-word-limit-transcendence/PROOF.md) | W44.5 | ✅ | [✓](review/reports/wave-44-5.md) |
| **66.** | [Gaussian mixtures for Hamming weights in different affine bases](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/bands/mixtures.md) | R038 | ⬜ | - |
| **66.** | [Counting divisors in the complementary range of Ford’s problem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ford/complement.md) | P11c | ⬜ | - |
| **68.** | [A finiteness criterion for rank losses in the secretary problem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/secretary/PROOF.md) | R077 | ⬜ | - |
| **68.** | [Exact quantitative lattice Helly numbers for 2 ≤ k ≤ d + 1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/general.md) | P9b | ⬜ | - |
| **70.** | [Typical star discrepancy of random digital nets over prime fields](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/larcher/uniform.md) | P15a | ⬜ | - |
| **71.** | [Exit probabilities for fractional Brownian motion near a boundary](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/splitting.md) | P4i | ⬜ | - |
| **71.** | [Lundberg’s conjectures on random perturbations of a planar center](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cycles/cycles.md) | R068 | ⬜ | - |
| **73.** | [Sharp size bounds for sparse relative expanders over prime fields](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/affine/affine.md) | R064 | ⬜ | - |
| **73.** | [Typical linear extension counts of random multidimensional orders](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/typical.md) | P6f | ⬜ | - |
| **75.** | [Singhal’s sandpile conjecture for three or more equal parts](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/multipartite.md) | P8e | ⬜ | - |
| **76.** | [Oscillating exponents for increasing subsequences of random walks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/oscillation.md) | P5c | ⬜ | - |
| **77.** | [A Poisson law for missing primes of central binomial coefficients](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/nondivisor/PROOF.md) | R046 | ⬜ | - |
| **78.** | [Brownian occupation times in a high-dimensional orthant](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/occupation-profile.md) | P10e | ⬜ | - |
| **78.** | [Minimum booksize across high-density Turán intervals](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/densebooks/PROOF.md) | P7g | ⬜ | - |
| **80.** | [Sublinear quantitative Helly bounds at finite planar Helly number](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/plane.md) | P9d | ⬜ | - |
| **81.** | [The local Ehrhart polynomial of a lattice polytope of large width](results/discrete-geometry-and-tilings/wave-1-1-nill-local-ehrhart-proof/PROOF.md) | W1.1 | ✅ | [✓](review/reports/wave-1-1.md) |
| **82.** | [Condorcet winner probabilities as voters and candidates grow](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newprob/PROOF.md) | R076 | ⚙️ | - |
| **82.** | [Sharp degree bounds for the number of linear extensions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/mpi.md) | P6d | ⚙️ | - |
| **84.** | [Proportional cutsets of order 1/n on every Boolean lattice level](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cutsets/percent.md) | R072 | ⚙️ | - |
| **84.** | [The typical logarithm of a positive Kostka number has order n⁷⁄⁸](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/partitions/kostka.md) | R086 | ⬜ | - |
| **86.** | [Brownian survival exponents for avoiding the bottom ranks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/laggard/bottom.md) | P10b | ⬜ | - |
| **87.** | [A logarithmic transition in the volume of Poisson zero cells](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/poisson/poisson.md) | P17a | ⬜ | - |
| **87.** | [A volume central limit theorem for the typical Poisson–Voronoi cell](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/poisson/voronoi.md) | P17b | ⬜ | - |
| **89.** | [Gibbs walks and joint equidistribution of irrational translates](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newnumber/PROOF.md) | R048 | ⬜ | - |
| **89.** | [Full-chain maximizers from towers of two- and three-dimensional cubes](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/towers/PROOF.md) | R036 | 🖥️ | - |
| **91.** | [Extremal linear extensions with few comparable or incomparable pairs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/components.md) | P6e | ⬜ | - |
| **91.** | [Exact minimum booksize on intervals of edge densities](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/booksize/PROOF.md) | P7h | ⚙️ | - |
| **93.** | [Sharp one-sided bounds for consecutive gaps on a circle](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/gaps/PROOF.md) | R113 | ⬜ | - |
| **93.** | [Gaussian and Tracy–Widom limits for Poisson cell shapes](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/poisson/partial.md) | P17c | ⬜ | - |
| **95.** | [The permutohedron uniquely optimizes Hilbert distortion](results/discrete-geometry-and-tilings/wave-36-5-permutohedron-optimal-euclidean-distortion/PROOF.md) | W36.5 | ✅ | [✓](review/reports/wave-36-5.md) |
| **95.** | [A disproof of Abundo–Pirozzi’s fractional integration conjecture](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/abundo.md) | P4j | 🖥️ | - |
| **95.** | [Rational irrationality exponents for first-order Mahler equations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/transcendence/PROOF.md) | R091 | ⬜ | - |
| | <a name="t5-major-advances"></a>**Tier 5. Major advances** (73) | | | |
| **98.** | [Optimal star discrepancy with Poisson correlations of every fixed order](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/dynamics26/PROOF.md) | R049 | ⬜ | - |
| **99.** | [The odd-cycle Ramsey number with at most two colour changes](results/graphs-and-algorithms/wave-9-6-odd-few-color-cycle-full-proof/PROOF.md) | W9.6 | ✅ | [✓](review/reports/wave-9-6.md) |
| **99.** | [Ramsey numbers for large even cycles versus even-rimmed wheels](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cycles/PROOF.md) | R051 | ⬜ | - |
| **101.** | [New factorial growth rates for classes of permutation tuples](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/tuples/PROOF.md) | R080 | ⚙️ | - |
| **102.** | [A Brownian limit for the crossing deficit of random tanglegrams](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/tangle/PROOF.md) | R067 | ⬜ | - |
| **103.** | [The leading term of Johnson graph metric dimension at fixed weight](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/extremal26/PROOF.md) | R093 | ⬜ | - |
| **104.** | [The sharp metric dimension coefficient 8/13 for Johnson triples](results/graphs-and-algorithms/wave-32-3-drera-spiga-johnson-triples/PROOF.md) | W32.3 | ✅ | [✓](review/reports/wave-32-3.md) |
| **104.** | [The least first value of a random longest increasing subsequence](results/enumerative-combinatorics/wave-36-4-lis-first-value-limit/PROOF.md) | W36.4 | 🟡 | [✓](review/reports/wave-36-4.md) |
| **106.** | [Sharp convergence rates for extreme gaps of a random walk](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walkgaps/PROOF.md) | R116 | ⬜ | - |
| **107.** | [An integral test for Halton–Kronecker discrepancy](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/hybrid/PROOF.md) | P15d | ⬜ | - |
| **108.** | [The maximum size of a neighbourly code and its equality cases](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/topology/PROOF.md) | R105 | ⬜ | - |
| **109.** | [The interval Schur conjecture fails at four colors](results/number-theory-and-additive/wave-51-7-aragao-chapman-ortega-souza-interval-schur/PROOF.md) | W51.7 | ✅ | [✓](review/reports/wave-51-7.md) |
| **110.** | [Walk ranks recover full information in Robbins’ problem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/rankwalk/PROOF.md) | R089 | ⬜ | - |
| **111.** | [Sharp bounds for clique-intersecting uniform hypergraphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/horizon/PROOF.md) | R075 | ⚙️ | - |
| **111.** | [Typical discrepancy of polynomial lattices with arbitrary monic moduli](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/larcher/digital.md) | P15b | ⚙️ | - |
| **113.** | [Integer realizations of sumset-intersection spectra containing 1](results/number-theory-and-additive/wave-55-6-arbitrary-sumset-intersection-spectra-in-z/PROOF.md) | W55.6 | ✅ | [✓](review/reports/wave-55-6.md) |
| **114.** | [Counting linear extensions of high-dimensional grids](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/grids/PROOF.md) | P6i | ⚙️ | - |
| **115.** | [Sharp expansion bounds for short affine maps on a prime field](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/affine/PROOF.md) | R087 | ⬜ | - |
| **116.** | [Nonpolytopality of Novik–Zheng Λ spheres beyond the cross-polytope](results/posets-and-topology/wave-14-4-lambda-sphere-nonpolytopality/PROOF.md) | W14.4 | ✅ | [✓](review/reports/wave-14-4.md) |
| **117.** | [Sharp packing densities for higher-dimensional rooks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/rooks/PROOF.md) | R125 | ⬜ | - |
| **118.** | [Riemann–Liouville persistence as the Hurst index tends to zero](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/rough.md) | P4k | ⬜ | - |
| **119.** | [A limit on sequential entropy arguments for union-closed sets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/union/PROOF.md) | R074 | ⬜ | - |
| **120.** | [Diagonal Ramsey numbers of even cycles with leaves at one vertex](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/graphs/PROOF.md) | R104 | ⚙️ | - |
| **121.** | [Equality of binary linear-code weight enumerators is C_=P-complete](results/algebra-and-coding/wave-41-8-binary-weight-enumerator-equality/PROOF.md) | W41.8 | 🟡 | [✓](review/reports/wave-41-8.md) |
| **121.** | [A negative answer to Elizalde–Noy Question 7.2](results/enumerative-combinatorics/wave-5-6-consecutive-avoidance-not-entire/PROOF.md) | W5.6 | ✅ | [✓](review/reports/wave-5-6.md) |
| **121.** | [Exact minimum degree-six monomial covers for every n](results/discrete-geometry-and-tilings/audit-2-3-sextic-minimum-monomial-covers/PROOF.md) | A.2.3 | ✅ | [✓](review/reports/audit-2-3.md) |
| **124.** | [Sharp product bounds for constant weighted cross-intersections](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/acz/weighted.md) | R136 | 🖥️ | - |
| **125.** | [Prime-support deletion thresholds near full density](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/support/near-full.md) | P16b | ⬜ | - |
| **126.** | [Packing disjoint Cayley trees at positive density](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/asymptotic/cayley/PROOF.md) | R101 | ⚙️ | - |
| **127.** | [Speyer’s nominal penultimate coefficient in every rank](projects/speyer-g-polynomial-and-panzer-n2/proofs/penultimate.md) | P2b | ✅ | [✓](review/reports/p2b.md) |
| **128.** | [A sharper diagonal Ramsey bound for wheels with even rims](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/wheels/PROOF.md) | R095 | ⬜ | - |
| **129.** | [Large chip-firing periods from one or two reversed arcs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/fresh/PROOF.md) | R119 | ⚙️ | - |
| **129.** | [Sharp local coplanarity bounds at points of definite curvature](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geometry-next/definite-all-dimensions.md) | P13c | ⬜ | - |
| **131.** | [Sharp asymptotics for batch codes with a fixed excess of items](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/batch/PROOF.md) | R100 | ⚙️ | - |
| **132.** | [Exact onset of root-count stabilization for monic p-adic polynomials](results/algebra-and-coding/audit-a3-monic-padic-root-stabilization/PROOF.md) | A.A3 | ✅ | [✓](review/reports/audit-a3.md) |
| **132.** | [The zero-radius forest theorem and an exact singleton law](results/analysis-probability-and-optimization/wave-51-2-berzunza-ojeda-janson-zero-radius-forests/PROOF.md) | W51.2 | ✅ | [✓](review/reports/wave-51-2.md) |
| **134.** | [A subquadratic construction for integer sumset races](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/additive/quadratic/subquadratic.md) | R120 | ⚙️ | - |
| **135.** | [The minimum number of Eulerian orientations up to a constant factor](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/asymptotic/Eulerian-orientations.md) | R121 | ⬜ | - |
| **136.** | [Optimal nonadaptive sign measurements on the folded cube](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/folded-cubes/PROOF.md) | R130 | ⚙️ | - |
| **137.** | [Nonrepetitive chromatic roots are dense in the complex plane](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/thue/DENSITY.md) | R066 | ⬜ | - |
| **138.** | [Three triangle densities at the Edwards book threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/books/PROOF.md) | P7i | ⚙️ | - |
| **139.** | [A diameter bound for multicolored Sperner simplices](results/posets-and-topology/wave-4-5-sperner-multicolor-proof/PROOF.md) | W4.5 | ✅ | [✓](review/reports/wave-4-5.md) |
| **139.** | [Planar drawings can require arbitrarily many disjoint convex curves](results/discrete-geometry-and-tilings/wave-15-7-disjoint-convex-curve-support/PROOF.md) | W15.7 | ⚙️ | [✓](review/reports/wave-15-7.md) |
| **139.** | [Ku’s grid-density conjectures and a torus counterexample](results/discrete-geometry-and-tilings/wave-20-8-monochromatic-grid-density-conjectures/PROOF.md) | W20.8 | 🟡 | [✓](review/reports/wave-20-8.md) |
| **142.** | [Small balls and no large anticomplete pairs in vertex-transitive graphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/balls/PROOF.md) | R103 | ⬜ | - |
| **143.** | [A parity gap for triangle-free multiple covers at the zero-rate threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/multicover/PROOF.md) | R073 | ⚙️ | - |
| **144.** | [Counting minimal strong digraphs through the linear term](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/digraph/digraph.md) | R088 | ⚙️ | - |
| **144.** | [The extremal tanglegram crossing deficit is linear at every size](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/tangle/arbitrary.md) | R069 | ⬜ | - |
| **146.** | [The exponential growth constant for random interval orders](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/interval.md) | P6g | ⬜ | - |
| **147.** | [Exponential growth of cyclic reverse layered permutations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/enumeration/PROOF.md) | R117 | 🖥️ | - |
| **148.** | [Persistence of a positive majority of Brownian particles](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/majority.md) | P10f | ⬜ | - |
| **149.** | [Sharp simultaneous Ehrhart lower bounds in high dimensions](partials/audit-b10-tsuchiya-ehrhart-simultaneous-asymptotic/PROOF.md) | A.B10 | ⚙️ | [✓](review/reports/audit-b10.md) |
| **149.** | [Strict unimodality of labelled triangle-free graph counts for large n](partials/audit-a6-triangle-free-eventual-unimodality/PROOF.md) | A.A6 | ⚙️ | [✓](review/reports/audit-a6.md) |
| **149.** | [The five-point quantitative lattice Helly number in every dimension](partials/wave-2-6-helly-five-all-dimensions/PROOF.md) | W2.6 | ✅ | [✓](review/reports/wave-2-6.md) |
| **149.** | [Zero-total forms: existence criterion and sharp divisor](projects/sarkozy-sos-problem-7-1/01-ordered-total-zero.md) | P3b | ⚙️ | [✓](review/reports/p3b.md) |
| **153.** | [Piecewise-linear and birational rowmotion on alt ν-Tamari lattices](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/dynamics/PROOF.md) | R118 | ⚙️ | - |
| **154.** | [Sharp online carpooling discrepancy at all time horizons](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/external/carpooling.md) | R123 | ⬜ | - |
| **155.** | [The exact C₄-free extremal number on 70 vertices is 301](results/graphs-and-algorithms/wave-39-8-c4-free-extremal-70-vertices/PROOF.md) | W39.8 | ✅ | [✓](review/reports/wave-39-8.md) |
| **156.** | [Perfect matching counts modulo eight in random graphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/HAFNIAN.md) | P14b | ⚙️ | - |
| **157.** | [Moving averages can fail unimodality in random grid extensions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/grids/single.md) | P6j | ⚙️ | - |
| **157.** | [The probability of a prescribed antichain order in a linear extension](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/antichain.md) | P6h | ⬜ | - |
| **159.** | [Exact invariant triangulation denominator for two regular simplexes](results/discrete-geometry-and-tilings/wave-19-1-product-simplex-exact-triangulation-denominator/PROOF.md) | W19.1 | ✅ | [✓](review/reports/wave-19-1.md) |
| **159.** | [Every exposed red cherry is optimal](results/graphs-and-algorithms/wave-54-6-convex-grabbing-greedy/PROOF.md) | W54.6 | ✅ | [✓](review/reports/wave-54-6.md) |
| **161.** | [Panzer’s two identities for Speyer polynomials of graphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/matroid/panzer-47.md) | P2m | ⚙️ | - |
| **162.** | [Minimum monochromatic four-cycle packings at even plane orders](partials/wave-7-1-monochromatic-c4-exact-even-plane-orders/PROOF.md) | W7.1 | ⚙️ | [✓](review/reports/wave-7-1.md) |
| **162.** | [Exact quadratic Steiner sparsifiers at bounded treewidth](partials/wave-5-7-steiner-sparsifiers-bounded-treewidth/PROOF.md) | W5.7 | ✅ | [✓](review/reports/wave-5-7.md) |
| **164.** | [Large gaps for binary quadratic forms with varying discriminant](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/forms/PROOF.md) | R134 | ⬜ | - |
| **165.** | [Exact law for the number of patterns in a random permutation](results/enumerative-combinatorics/wave-24-3-random-permutation-pattern-law/PROOF.md) | W24.3 | ⚙️ | [✓](review/reports/wave-24-3.md) |
| **166.** | [Relative asymptotics for avoiding layered set partitions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/layered/PROOF.md) | R090 | ⬜ | - |
| **166.** | [Fluctuations of distinct palindromes and squares in random words](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/palindrome/PROOF.md) | R109 | ⬜ | - |
| **168.** | [PSD zero forcing for Steiner triple system incidence graphs](results/graphs-and-algorithms/wave-32-6-deaett-hall-steiner-psd-zero-forcing/PROOF.md) | W32.6 | ✅ | [✓](review/reports/wave-32-6.md) |
| **168.** | [Composite group counts in three dimensions](projects/colorful-convex-partitions/README.md#theorem-register) | P1b | 🖥️ | [✓](review/reports/p1b.md) |
| **168.** | [Signed lists of lengths two through four](projects/sarkozy-sos-problem-7-1/mixed-sign-arity-four.md) | P3c | ⚙️ | [✓](review/reports/p3c.md) |
| | <a name="t6-strong-general-results"></a>**Tier 6. Strong general results** (64) | | | |
| **171.** | [Every K2,3-free graph with a medico vertex is a partial cube](results/graphs-and-algorithms/wave-27-8-k-median-partial-cube-embedding/PROOF.md) | W27.8 | ✅ | [✓](review/reports/wave-27-8.md) |
| **171.** | [Classifying triplets in random ordered hypermatchings](results/graphs-and-algorithms/wave-51-6-dudek-grytczuk-przybylo-rucinski-nonharmonious-triples/PROOF.md) | W51.6 | ⬜ | [✓](review/reports/wave-51-6.md) |
| **173.** | [Sharp discrepancy bounds for binary nested perfect necklaces](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/necklaces/PROOF.md) | P15f | ⬜ | - |
| **174.** | [Periodic asymptotics for invariant sets of Ewens permutations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/permutations/PROOF.md) | R131 | ⬜ | - |
| **175.** | [Quadratic failure near the symmetric rendezvous threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/stoch26/PROOF.md) | R122 | ⬜ | - |
| **176.** | [Negative coefficients for m > 4 in Andrews–El Bachraoui Problem 1](results/number-theory-and-additive/audit-1-1-andrews-el-bachraoui-open-problem-1/PROOF.md) | A.1.1 | 🟢 | [✓](review/reports/audit-1-1.md) |
| **177.** | [Intersections containing translates with logarithmic separation](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/horizon/separated.md) | R111 | ⬜ | - |
| **178.** | [Extremal graphs for weighted adjacency spread](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/spectral26/PROOF.md) | R112 | 🖥️ | - |
| **179.** | [Minimum clumsy-packing density for connected mixed palettes](results/discrete-geometry-and-tilings/audit-a4-connected-clumsy-palette-density/PROOF.md) | A.A4 | ✅ | [✓](review/reports/audit-a4.md) |
| **179.** | [Manin matrix varieties are reducible and not Cohen–Macaulay](results/algebra-and-coding/wave-36-1-manin-variety-two-components/PROOF.md) | W36.1 | ⚙️ | [✓](review/reports/wave-36-1.md) |
| **181.** | [Algebraic independence of limiting border probabilities for words](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/words/PROOF.md) | R149 | ⚙️ | - |
| **182.** | [Uniform metric bounds for quadratic discrepancy in fixed dimension](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/quadratics/PROOF.md) | R141 | ⬜ | - |
| **183.** | [Escape from singularity in the incremental random-matrix walk](results/analysis-probability-and-optimization/wave-42-2-random-matrix-walk-singularity/PROOF.md) | W42.2 | ⚙️ | [✓](review/reports/wave-42-2.md) |
| **183.** | [Counterexamples to the normalized curvature–diameter conjecture](results/graphs-and-algorithms/wave-2-5-curvature-counterexample-hypercube-blowups/PROOF.md) | W2.5 | ✅ | [✓](review/reports/wave-2-5.md) |
| **183.** | [Unweighted determinant minors fail the Sperner property](results/posets-and-topology/audit-d7-determinant-sperner-mo288872/PROOF.md) | A.D7 | ✅ | [✓](review/reports/audit-d7.md) |
| **186.** | [From expected prefix discrepancy to terminal failure probabilities](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/external/terminal.md) | R124 | ⬜ | - |
| **187.** | [A sphere whose canonical 2-stacked filling is not a topological ball](results/posets-and-topology/wave-3-8-stacked-filling-double-suspension-counterexample/PROOF.md) | W3.8 | ⬜ | [✓](review/reports/wave-3-8.md) |
| **187.** | [Exact positions of the unique Erdős–Szekeres subsequence](results/enumerative-combinatorics/wave-45-3-unique-erdos-szekeres-positions/PROOF.md) | W45.3 | ✅ | [✓](review/reports/wave-45-3.md) |
| **187.** | [The binomial-basis coefficients of nested binomials are log-concave](results/enumerative-combinatorics/wave-59-2-nested-binomial-log-concavity/PROOF.md) | W59.2 | ✅ | [✓](review/reports/wave-59-2.md) |
| **190.** | [Sharp bounds for disjoint coverings with one repeated modulus](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/numbers/quadratic.md) | R142 | ⚙️ | - |
| **191.** | [The unrestricted inducibility of Q4 is 1/2](results/graphs-and-algorithms/wave-4-3-q4-unrestricted-inducibility/PROOF.md) | W4.3 | ✅ | [✓](review/reports/wave-4-3.md) |
| **191.** | [The escaping local limits of every Fermat spiral](results/discrete-geometry-and-tilings/wave-14-2-fermat-spiral-chabauty-limits/PROOF.md) | W14.2 | ⚙️ | [✓](review/reports/wave-14-2.md) |
| **191.** | [Simple adjacency spectrum of Feigenbaum graphs at all levels n >= 2](results/graphs-and-algorithms/audit-2-5-feigenbaum-simple-spectrum/PROOF.md) | A.2.5 | ✅ | [✓](review/reports/audit-2-5.md) |
| **194.** | [Divergence rates for optimal expected rank loss in secretary problems](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/secretary/growth.md) | R145 | ⬜ | - |
| **195.** | [Microscopic Poisson statistics can miss anomalies at larger scales](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/dynamics26/INHOMOGENEOUS.md) | R144 | ⬜ | - |
| **196.** | [Arithmetic-free quartic threshold for Wilf (draft)](partials/wave-1-5-wilf-quartic-bound-draft/PROOF.md) | W1.5 | ⬜ | [✓](review/reports/wave-1-5.md) |
| **196.** | [Clustered-majority theorem](projects/colorful-convex-partitions/01-clustered-majority.md) | P1d | ⚙️ | [✓](review/reports/p1d.md) |
| **198.** | [Real-rooted descents of (n−4)-stack-sortable permutations](results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/PROOF.md) | W56.7 | ✅ | [✓](review/reports/wave-56-7.md) |
| **199.** | [SOS-hyperbolicity of derivatives of definite symmetric pencils](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/analytic/directions.md) | R129 | ⬜ | - |
| **200.** | [Two asymptotic regimes for Stanley’s alternating-block subsequences](results/analysis-probability-and-optimization/wave-60-7-mo210098-stanley-crossover/PROOF.md) | W60.7 | ⚙️ | [✓](review/reports/wave-60-7.md) |
| **201.** | [Improved discrepancy bounds for Hammersley–lattice point sets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/hybrid/PROOF.md#5-a-finite-corollary) | P15e | ⬜ | - |
| **202.** | [No uniform single-direction recurrence for the LIS array](results/enumerative-combinatorics/wave-53-7-lis-bivariate-nonholonomic/PROOF.md) | W53.7 | ⬜ | [✓](review/reports/wave-53-7.md) |
| **202.** | [The sharp constant 81215/144144 for closed-neighborhood maxima](self-posed/audit-c3-closed-neighborhood-maxima-sharp-constant/PROOF.md) | A.C3 | ✅ | [✓](review/reports/audit-c3.md) |
| **204.** | [Strict log-concavity across the seaweed index range for large sizes](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/enumeration/MIDDLE.md) | R148 | ⚙️ | - |
| **205.** | [Sharp intersection bounds for typical uniform hypergraph targets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/horizon/patterns.md) | R128 | ⬜ | - |
| **206.** | [The sharp worst-case norm of a compressed random permutation](results/analysis-probability-and-optimization/wave-42-6-random-permutation-compression/PROOF.md) | W42.6 | ✅ | [✓](review/reports/wave-42-6.md) |
| **206.** | [A uniform additive constant in online component stopping on trees](results/graphs-and-algorithms/wave-32-7-lason-online-tree-components-constant/PROOF.md) | W32.7 | ⬜ | [✓](review/reports/wave-32-7.md) |
| **206.** | [Log-free bounds for the diameter of sumset races](partials/audit-b8-sumset-race-diameter-bounds/PROOF.md) | A.B8 | ⬜ | [✓](review/reports/audit-b8.md) |
| **206.** | [Low-rank Speyer positivity through five; cubic through six](projects/speyer-g-polynomial-and-panzer-n2/proofs/low-rank.md) | P2c | ✅ | [✓](review/reports/p2c.md) |
| **210.** | [The Feigenbaum empirical spectral distribution has a continuous limit](results/graphs-and-algorithms/wave-11-f-feigenbaum-spectral-limit/PROOF.md) | W11.F | ✅ | [✓](review/reports/wave-11-f.md) |
| **210.** | [The leading logarithm of the number of minimally strong digraphs](partials/wave-46-8-minimally-strong-digraph-log-asymptotics/PROOF.md) | W46.8 | ⚙️ | [✓](review/reports/wave-46-8.md) |
| **210.** | [First-cut obstructions for colorful convex partitions](projects/colorful-convex-partitions/06-three-group-obstruction-and-dimension-lift.md) | P1c | 🖥️ | [✓](review/reports/p1c.md) |
| **213.** | [The optimal symmetric rendezvous curve for deadlines just above one](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/stoch26/after-one.md) | R132 | ⬜ | - |
| **214.** | [Exact covering numbers for subspaces meeting a fixed flat](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/qcover/PROOF.md) | R154 | ⬜ | - |
| **215.** | [Exact planar specialty for every exceptional edge count](results/graphs-and-algorithms/wave-45-5-planar-specialty-question-24/PROOF.md) | W45.5 | 🟢 | [✓](review/reports/wave-45-5.md) |
| **216.** | [Avoiding abstract squares with planar constraint graphs](results/enumerative-combinatorics/wave-51-3-grytczuk-pawlik-pleszczynski-planar-abstract-squares/PROOF.md) | W51.3 | ⚙️ | [✓](review/reports/wave-51-3.md) |
| **217.** | [Carousel tournament inducibility within a universal factor](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newstructure/PROOF.md) | R127 | ⬜ | - |
| **218.** | [The exact six-point lattice Helly number in every dimension](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/PROOF.md) | P9c | 🖥️ | - |
| **219.** | [A classification and character formula for the anchored factorizations](results/algebra-and-coding/wave-60-6-mo228710-anchored-factorizations/PROOF.md) | W60.6 | 🟡 | [✓](review/reports/wave-60-6.md) |
| **219.** | [Minimum spanning-tree leaf covers via separator coloring](results/graphs-and-algorithms/wave-45-8-spanning-tree-leaf-cover/PROOF.md) | W45.8 | ⚙️ | [✓](review/reports/wave-45-8.md) |
| **219.** | [A criterion for all triples of prefix reversals](results/enumerative-combinatorics/wave-16-2-pancake-prefix-reversal-full-test/PROOF.md) | W16.2 | 🟡 | [✓](review/reports/wave-16-2.md) |
| **219.** | [The sharp one-third translate packing bound for solvable groups](self-posed/wave-42-1-prescribed-size-solvable-group-tiling/PROOF.md) | W42.1 | ✅ | [✓](review/reports/wave-42-1.md) |
| **223.** | [The limiting law of a random binary permanent modulo eight](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/mod-eight.md) | P14c | ⬜ | - |
| **224.** | [Mixed-sign existence criteria in arbitrary arity](projects/sarkozy-sos-problem-7-1/05-signed-families.md) | P3d | ⚙️ | [✓](review/reports/p3d.md) |
| **224.** | [Panzer’s second invariant for three graph families](projects/speyer-g-polynomial-and-panzer-n2/proofs/panzer-n2.md) | P2d | 🖥️ | [✓](review/reports/p2d.md) |
| **224.** | [Clone-block, terminal-block and ordinary-flat identities](projects/speyer-g-polynomial-and-panzer-n2/proofs/clone-recursion.md) | P2e | ⚙️ | [✓](review/reports/p2e.md) |
| **227.** | [Twelve edge deletions at the spectral Moore bipartiteness threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/eigen26/PROOF.md) | R151 | ⬜ | - |
| **228.** | [Computing limiting values in symmetric rendezvous](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/stoch26/compression.md) | R158 | ⬜ | - |
| **229.** | [Minimum bases and extremizers for coloopless paving matroids](self-posed/wave-49-1-coloopless-paving-extremal-bases/PROOF.md) | W49.1 | ✅ | [✓](review/reports/wave-49-1.md) |
| **230.** | [Prime-power colorful partitions by splitting a color into digit packets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/colorful-next/digit-packets.md) | P1g | ⬜ | - |
| **231.** | [Two-clique-coloring one-bend grid paths is NP-complete](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cliquegrid/PROOF.md) | R161 | ⚙️ | - |
| **232.** | [Chu proof packet: precise combined scope](results/number-theory-and-additive/wave-2-1-chu-scope-audit/PROOF.md) | W2.1 | ⬜ | [✓](review/reports/wave-2-1.md) |
| **232.** | [A uniform genus bound for deformed monotone Hurwitz interlacing](partials/wave-16-6-monotone-hurwitz-uniform-genus/PROOF.md) | W16.6 | ⚙️ | [✓](review/reports/wave-16-6.md) |
| **234.** | [An invertible bipartite graph whose permanent resists one edit](results/algebra-and-coding/wave-10-4-dense-permanent-one-edit-counterexample/PROOF.md) | W10.4 | ✅ | [✓](review/reports/wave-10-4.md) |
| | <a name="t7-strong-scoped-advances"></a>**Tier 7. Strong scoped advances** (32) | | | |
| **235.** | [A regular irreducible CIS graph need not be vertex-transitive](results/graphs-and-algorithms/wave-33-2-dobson-regular-cis-counterexample/PROOF.md) | W33.2 | 🟡 | [✓](review/reports/wave-33-2.md) |
| **236.** | [Counting period sets of words with small least period](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/periods/hierarchy.md) | R152 | ⚙️ | - |
| **237.** | [The logarithmic correction to alternating-permutation embeddings](results/analysis-probability-and-optimization/wave-31-8-online-embedding-alternating-asymptotic/PROOF.md) | W31.8 | ⚙️ | [✓](review/reports/wave-31-8.md) |
| **237.** | [Counting word-trees for arbitrary words](results/enumerative-combinatorics/wave-53-1-chapuy-word-trees/PROOF.md) | W53.1 | ✅ | [✓](review/reports/wave-53-1.md) |
| **239.** | [When the simplex bound for equilateral sets fails near two and four](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newgeo/PROOF.md) | R170 | ⬜ | - |
| **240.** | [A finite commutative medial magma with no large row matching](results/algebra-and-coding/wave-38-1-medial-magma-matching-counterexample/PROOF.md) | W38.1 | 🟡 | [✓](review/reports/wave-38-1.md) |
| **241.** | [Exponentially many even chip-firing periods on one graph](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/fresh/timer.md) | R150 | ⚙️ | - |
| **241.** | [The smallest parallel chip-firing period above a chip threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/fresh/stability.md) | R159 | ⚙️ | - |
| **243.** | [One extra colour can multiply recolouring diameter by a linear factor](results/graphs-and-algorithms/wave-33-7-cambie-unbounded-recolouring-jump/PROOF.md) | W33.7 | ⬜ | [✓](review/reports/wave-33-7.md) |
| **243.** | [Almost every binary shuffle square has many roots](results/enumerative-combinatorics/wave-51-4-datko-pawlik-roots-of-binary-shuffle-squares/PROOF.md) | W51.4 | ⬜ | [✓](review/reports/wave-51-4.md) |
| **245.** | [Finite Heisenberg growth polynomials in every dimension](results/algebra-and-coding/wave-36-6-finite-heisenberg-spherical-growth/PROOF.md) | W36.6 | ⚙️ | [✓](review/reports/wave-36-6.md) |
| **245.** | [The exact sign of the rectangle-partition Wronskian](results/enumerative-combinatorics/wave-44-1-partition-wronskian-exact-sign/PROOF.md) | W44.1 | 🟡 | [✓](review/reports/wave-44-1.md) |
| **245.** | [Exact counts for simultaneous Dyck subsequence avoidance](results/enumerative-combinatorics/wave-55-8-multiple-dyck-subsequence-avoidance/PROOF.md) | W55.8 | ⚙️ | [✓](review/reports/wave-55-8.md) |
| **245.** | [Algebraic generating functions at every finite pop-stack depth](partials/wave-13-4-all-finite-depth-pop-stack-gf/PROOF.md) | W13.4 | ✅ | [✓](review/reports/wave-13-4.md) |
| **249.** | [The one-dimensional star discrepancy constant exceeds 0.06659](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/star/PROOF.md) | R164 | 🖥️ | - |
| **250.** | [Monotone path lengths on any product of simplices are log-concave](results/discrete-geometry-and-tilings/wave-55-1-product-simplex-log-concavity/PROOF.md) | W55.1 | ⬜ | [✓](review/reports/wave-55-1.md) |
| **251.** | [Inverse theorem for restricted products in biordered groups](self-posed/wave-45-6-biordered-restricted-products/PROOF.md) | W45.6 | ⚙️ | [✓](review/reports/wave-45-6.md) |
| **251.** | [An exponential saving for half-length cycles in cubic graphs](results/graphs-and-algorithms/wave-44-8-cubic-half-cycle-exponential-saving/PROOF.md) | W44.8 | ⚙️ | [✓](review/reports/wave-44-8.md) |
| **253.** | [A binary polytope whose Cartesian square saves an inequality](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/polyhedral/PROOF.md) | R140 | ⚙️ | - |
| **254.** | [Polynomial-time exact probability of graphical IID degree tuples](self-posed/wave-43-8-weighted-graphical-degree-count/PROOF.md) | W43.8 | ⚙️ | [✓](review/reports/wave-43-8.md) |
| **255.** | [Random hypergraph matching counts with growing moduli](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/sparse.md) | P14e | ⬜ | - |
| **256.** | [Matching counts modulo fixed rings in sparser random hypergraphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/sparser.md) | P14d | ⬜ | - |
| **257.** | [The exact finite-grid Jensen stability constants](results/analysis-probability-and-optimization/wave-60-1-exact-jensen-stability-on-finite-grids/PROOF.md) | W60.1 | 🟡 | [✓](review/reports/wave-60-1.md) |
| **257.** | [Palindromicity and root counterexamples for nested binomials](results/enumerative-combinatorics/wave-57-5-nested-binomial-polynomial-conjectures/PROOF.md) | W57.5 | 🟡 | [✓](review/reports/wave-57-5.md) |
| **259.** | [The asymptotic clause of Caro–Lauri–Zarb Problem 7](results/graphs-and-algorithms/wave-9-2-degree-monotone-asymptotic-proof/PROOF.md) | W9.2 | ⬜ | [✓](review/reports/wave-9-2.md) |
| **260.** | [Nested semi-perfect necklaces that fail perfection only at the top](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/necklaces/semi.md) | P15g | ⚙️ | - |
| **261.** | [All dominant coloring profiles of two-width Ferrers boards](partials/wave-41-2-two-width-ferrers-all-color-profiles/PROOF.md) | W41.2 | ⚙️ | [✓](review/reports/wave-41-2.md) |
| **262.** | [Strict concavity of the Alzer–Berg Bernstein boundary](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newanalysis/PROOF.md) | R166 | 🖥️ | - |
| **263.** | [Chromatic numbers of circulants with an arithmetic pair of jumps](self-posed/wave-40-3-circulants-arithmetic-pair-chromatic/PROOF.md) | W40.3 | 🖥️ | [✓](review/reports/wave-40-3.md) |
| **264.** | [The conditional count of invariant sets of Ewens permutations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/permutations/multiplicity.md) | R160 | ⬜ | - |
| **265.** | [The proposed 2n−4 distance-query optimum fails at six vertices](results/graphs-and-algorithms/wave-59-7-tree-diameter-distance-query-optimality-counterexample/PROOF.md) | W59.7 | 🟢 | [✓](review/reports/wave-59-7.md) |
| **266.** | [Rank-two index coding over every fixed finite field](results/algebra-and-coding/wave-3-1-minrank-two-projective-line/PROOF.md) | W3.1 | 🟡 | [✓](review/reports/wave-3-1.md) |
| | <a name="t8-strong-specialized-results"></a>**Tier 8. Strong specialized results** (31) | | | |
| **267.** | [Words without adjacent ones in high-rate Reed–Muller cosets](partials/wave-46-2-reed-muller-runlength-high-rate/PROOF.md) | W46.2 | ⬜ | [✓](review/reports/wave-46-2.md) |
| **268.** | [A power saving for the mean probability of equal permutation orders](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/orders/PROOF.md) | R163 | ⬜ | - |
| **269.** | [A bijection for strong digraphs and cycles of tournaments](bijections-and-methods/wave-10-2-gessel-strong-digraph-cycle-bijection/PROOF.md) | W10.2 | ⚙️ | [✓](review/reports/wave-10-2.md) |
| **269.** | [A growing number of missing sums under a matching deletion](results/number-theory-and-additive/wave-1-2-ouyang-logarithmic-missing-sums/PROOF.md) | W1.2 | ⬜ | [✓](review/reports/wave-1-2.md) |
| **269.** | [Every real number is an attainable limiting derangement proportion](results/enumerative-combinatorics/wave-15-3-derangement-proportion-interval/PROOF.md) | W15.3 | ⚙️ | [✓](review/reports/wave-15-3.md) |
| **272.** | [Disjoint positional additive factors of the integers](results/number-theory-and-additive/wave-36-8-disjoint-positional-additive-factors/PROOF.md) | W36.8 | ⚙️ | [✓](review/reports/wave-36-8.md) |
| **273.** | [Computing Mahler irrationality exponents above two](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/transcendence/EFFECTIVE.md) | R173 | ⬜ | - |
| **274.** | [Sharper bounds for covering a cube with two-direction rooks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/rooks/flags.md) | R171 | 🖥️ | - |
| **275.** | [Mellit's ULU = NU: an elementary Bruhat-cell count](bijections-and-methods/wave-34-2-mellit-ulu-nu/PROOF.md) | W34.2 | ⬜ | [✓](review/reports/wave-34-2.md) |
| **275.** | [The exact spectrum of smooth unit-edge lattice polygons](results/discrete-geometry-and-tilings/wave-47-3-smooth-unit-edge-polygon-spectrum/PROOF.md) | W47.3 | 🖥️ | [✓](review/reports/wave-47-3.md) |
| **275.** | [Eventual unimodality for iterated pyramids](results/discrete-geometry-and-tilings/wave-55-2-iterated-pyramid-eventual-unimodality/PROOF.md) | W55.2 | ⬜ | [✓](review/reports/wave-55-2.md) |
| **275.** | [Logarithmically many shattered parts can be necessary](results/posets-and-topology/wave-46-3-shattered-partition-log-lower-bound/PROOF.md) | W46.3 | ⬜ | [✓](review/reports/wave-46-3.md) |
| **275.** | [The exact worst boundary-box ratio for order polytopes](results/posets-and-topology/wave-47-2-order-polytope-boundary-box-ratio/PROOF.md) | W47.2 | ⬜ | [✓](review/reports/wave-47-2.md) |
| **280.** | [Ramsey numbers for even cycles with unequal leaf counts](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/graphs/off_diagonal.md) | R167 | ⬜ | - |
| **281.** | [Four coplanar points are optimal in ambient dimension four](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/extremal/dimension-four.md) | P13b | ⚙️ | - |
| **282.** | [A simplex–matrix bijection for the classical parking-function polytope](bijections-and-methods/wave-7-4-parking-function-simplex-matrix-bijection/PROOF.md) | W7.4 | ⬜ | [✓](review/reports/wave-7-4.md) |
| **283.** | [Signed Poisson estimates for fixed points and forbidden adjacencies](self-posed/wave-41-1-bounded-degree-adjacency-joint-law/PROOF.md) | W41.1 | ⬜ | [✓](review/reports/wave-41-1.md) |
| **284.** | [Laudone’s penultimate-singleton inequality at every size](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/enumeration/LAUDONE.md) | R177 | 🖥️ | - |
| **285.** | [Regular polygons in centered polygonal grids](results/discrete-geometry-and-tilings/wave-52-6-centered-n-gon-regular-subpolygons/PROOF.md) | W52.6 | ⬜ | [✓](review/reports/wave-52-6.md) |
| **286.** | [Representative map spanning trees are NP-hard for triangular regions](results/graphs-and-algorithms/wave-15-6-representative-map-spanning-trees/PROOF.md) | W15.6 | ⬜ | [✓](review/reports/wave-15-6.md) |
| **287.** | [Positive alternating prefixes are strongly NP-complete](results/graphs-and-algorithms/wave-43-2-positive-alternating-prefixes/PROOF.md) | W43.2 | ⚙️ | [✓](review/reports/wave-43-2.md) |
| **288.** | [Classifying irreducible exact covering systems of length pqr](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/numbers/triples.md) | R169 | ⚙️ | - |
| **289.** | [Generating totally balanced hypergraphs by reverse nest elimination](bijections-and-methods/wave-55-5-generating-totally-balanced-hypergraphs/PROOF.md) | W55.5 | ⚙️ | [✓](review/reports/wave-55-5.md) |
| **290.** | [Positivity tests for weighted Ehrhart series in corank one](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/polyhedral/fibers.md) | R174 | ⚙️ | - |
| **291.** | [Convex subgraphs inherit a medico vertex](results/graphs-and-algorithms/wave-22-7-convex-subgraphs-of-kmedian-graphs/PROOF.md) | W22.7 | ✅ | [✓](review/reports/wave-22-7.md) |
| **292.** | [Exact tree (t,r)-broadcast domination beyond path decompositions](results/graphs-and-algorithms/wave-33-3-tree-broadcast-domination-profiles/PROOF.md) | W33.3 | ⚙️ | [✓](review/reports/wave-33-3.md) |
| **292.** | [Stock conditions, supercell rounding and bridge criteria](projects/colorful-convex-partitions/21-remainder-closure.md) | P1e | ⚙️ | [✓](review/reports/p1e.md) |
| **292.** | [Positivity for structured short-circuit and cocircuit families](projects/speyer-g-polynomial-and-panzer-n2/structured-short-circuit/README.md) | P2f | ⚙️ | [✓](review/reports/p2f.md) |
| **295.** | [Intersections containing groups of close translates](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/horizon/close.md) | R168 | ⬜ | - |
| **296.** | [A bounded poset with more negative Cartan eigenvalues](results/posets-and-topology/wave-37-1-cartan-inertia-negative-majority/PROOF.md) | W37.1 | 🖥️ | [✓](review/reports/wave-37-1.md) |
| **297.** | [Quartic benchmark: bound 88 and structural exclusion](projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-loopless-88-and-eight-cycles.md) | P3e | ⚙️ | [✓](review/reports/p3e.md) |
| | <a name="t9-substantial-contributions"></a>**Tier 9. Substantial contributions** (46) | | | |
| **298.** | [Xu–Yan Problem 5.8 has a negative answer](results/algebra-and-coding/wave-50-3-xu-yan-t-eight-squares/PROOF.md) | W50.3 | 🟢 | [✓](review/reports/wave-50-3.md) |
| **298.** | [The robust line-graph inequality fails, minimally at five vertices](results/graphs-and-algorithms/wave-51-5-bacso-patkos-tuza-vizer-robust-line-graph/PROOF.md) | W51.5 | 🟡 | [✓](review/reports/wave-51-5.md) |
| **300.** | [Gaussian convex-hull intersection probabilities in the plane and space](partials/wave-59-6-planar-gaussian-radon-concavity/PROOF.md) | W59.6 | 🖥️ | [✓](review/reports/wave-59-6.md) |
| **300.** | [Sublinear doubly resolving sets for folded hypercubes](partials/wave-16-8-folded-cube-doubly-resolving/PROOF.md) | W16.8 | ⚙️ | [✓](review/reports/wave-16-8.md) |
| **302.** | [The local parameter of the folded cube has order n²⁄³](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/folded-cubes/local.md) | R175 | ⬜ | - |
| **303.** | [The sharp exponential rate of the two-path Manhattan determinant](partials/wave-43-6-manhattan-determinant-entropy/PROOF.md) | W43.6 | ⚙️ | [✓](review/reports/wave-43-6.md) |
| **303.** | [The exact shortest length of a 4-permutation-avoiding word](results/enumerative-combinatorics/wave-42-5-four-permutation-avoiding-words/PROOF.md) | W42.5 | ⚙️ | [✓](review/reports/wave-42-5.md) |
| **303.** | [A sublinear grid coloring avoiding two constant diagonals](partials/wave-46-5-grid-no-equal-diagonals/PROOF.md) | W46.5 | ⬜ | [✓](review/reports/wave-46-5.md) |
| **306.** | [Counterexamples to joint position-number extremality](results/graphs-and-algorithms/wave-41-3-sparse-general-monophonic-position/PROOF.md) | W41.3 | 🟡 | [✓](review/reports/wave-41-3.md) |
| **306.** | [Exact planar line-cover numbers: dodecahedron 9, icosahedron 15](results/discrete-geometry-and-tilings/wave-58-3-platonic-line-cover-numbers/PROOF.md) | W58.3 | 🖥️ | [✓](review/reports/wave-58-3.md) |
| **306.** | [Exact constants for fractional-part and nearest-integer sums](results/number-theory-and-additive/wave-37-3-weighted-fractional-and-nearest-sums/PROOF.md) | W37.3 | ⚙️ | [✓](review/reports/wave-37-3.md) |
| **309.** | [A logarithmic gain for avoiding affine and linear flats in grids](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/lowgeometry/PROOF.md) | R178 | ⬜ | - |
| **310.** | [Prescribing iterated conditional tail means with an entire MGF](results/analysis-probability-and-optimization/wave-37-4-prescribed-conditional-tail-means/PROOF.md) | W37.4 | ⬜ | [✓](review/reports/wave-37-4.md) |
| **310.** | [Covariance and concentration of powers in random words](results/analysis-probability-and-optimization/wave-44-4-covariance-of-word-powers/PROOF.md) | W44.4 | ⬜ | [✓](review/reports/wave-44-4.md) |
| **310.** | [Domatically perfect three-dimensional path grids](partials/wave-54-3-3d-domatically-perfect-grids/PROOF.md) | W54.3 | 🖥️ | [✓](review/reports/wave-54-3.md) |
| **310.** | [Sharp convergence rates for asymmetric Stengle interval problems](self-posed/wave-28-6-sharp-stengle-rates-asymmetric-odd-boundaries/PROOF.md) | W28.6 | ⬜ | [✓](review/reports/wave-28-6.md) |
| **314.** | [Testing sharpness of the Grundy total domination degree bound](results/graphs-and-algorithms/wave-26-6-sharp-grundy-total-degree-bound/PROOF.md) | W26.6 | ⚙️ | [✓](review/reports/wave-26-6.md) |
| **315.** | [A determinant formula for words without repeated bigrams](results/enumerative-combinatorics/wave-41-6-bigram-trail-determinant/PROOF.md) | W41.6 | ⚙️ | [✓](review/reports/wave-41-6.md) |
| **316.** | [A p-adic limit for normalized Fourier permanents at prime powers](self-posed/wave-48-5-cyclic-fourier-permanent-padic/PROOF.md) | W48.5 | ⚙️ | [✓](review/reports/wave-48-5.md) |
| **316.** | [No finite-period Gaussian Ehrhart rule for odd-denominator squares](self-posed/wave-47-7-gaussian-square-no-finite-period/PROOF.md) | W47.7 | ⚙️ | [✓](review/reports/wave-47-7.md) |
| **318.** | [Balanced gamma vectors for graded posets with few levels](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/poly26/PROOF.md) | R179 | ⬜ | - |
| **319.** | [One-pass near-optimal packing of disjoint subsequences](self-posed/wave-48-1-disjoint-subsequence-quantitative/PROOF.md) | W48.1 | ⬜ | [✓](review/reports/wave-48-1.md) |
| **320.** | [The Archer–Laudone factor-of-three period equivalence is false](results/enumerative-combinatorics/wave-33-1-archer-laudone-fundamental-period/PROOF.md) | W33.1 | ✅ | [✓](review/reports/wave-33-1.md) |
| **320.** | [Exact dyadic row maxima of Stern polynomials at positive arguments](results/number-theory-and-additive/wave-13-7-stern-polynomial-row-maxima/PROOF.md) | W13.7 | ⚙️ | [✓](review/reports/wave-13-7.md) |
| **320.** | [Which long diagonals force concurrence in a projective cube?](results/discrete-geometry-and-tilings/wave-45-7-cube-diagonal-concurrence/PROOF.md) | W45.7 | ⚙️ | [✓](review/reports/wave-45-7.md) |
| **323.** | [A fixed symmetric power determines the permutation’s cycle type](self-posed/wave-29-5-recovering-permutation-cycles-from-symmetric-powers/PROOF.md) | W29.5 | ⬜ | [✓](review/reports/wave-29-5.md) |
| **323.** | [Balancing signs enlarges mixed sumsets of same-step progressions](self-posed/wave-26-2-two-progressions-mixed-fold-monotonicity/PROOF.md) | W26.2 | ⚙️ | [✓](review/reports/wave-26-2.md) |
| **325.** | [Divisor words and gaps between ultrafriable integers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/diophantine/divisor-words.md) | R180 | ⬜ | - |
| **326.** | [A uniform asymptotic for ordered edge-disjoint Cayley trees](partials/wave-43-5-disjoint-cayley-trees-uniform-asymptotics/PROOF.md) | W43.5 | ⚙️ | [✓](review/reports/wave-43-5.md) |
| **326.** | [Poisson windows for each fixed cycle rank in square-box percolation](partials/wave-47-8-percolation-fixed-cycle-rank-poisson/PROOF.md) | W47.8 | ⬜ | [✓](review/reports/wave-47-8.md) |
| **326.** | [D-finiteness changes at four identical compressed turns](self-posed/wave-36-2-grid-path-four-turns/PROOF.md) | W36.2 | ⚙️ | [✓](review/reports/wave-36-2.md) |
| **326.** | [Minimum volume and second-dilation bounds for empty simplices](self-posed/wave-51-8-empty-simplex-second-dilate-minimum/PROOF.md) | W51.8 | ⚙️ | [✓](review/reports/wave-51-8.md) |
| **330.** | [The exact clumsy free packing number of every L-polyomino](results/discrete-geometry-and-tilings/wave-52-2-finite-free-l-classification/PROOF.md) | W52.2 | 🖥️ | [✓](review/reports/wave-52-2.md) |
| **330.** | [The exact clumsy free packing number of every T-polyomino](results/discrete-geometry-and-tilings/wave-52-3-finite-free-t-classification/PROOF.md) | W52.3 | 🖥️ | [✓](review/reports/wave-52-3.md) |
| **332.** | [Real stability for layered posets with overlapping matching gaps](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/polyhedral/matching.md) | R181 | ⚙️ | - |
| **333.** | [The XOR-quotient orbit diverges exactly for even divisors](results/number-theory-and-additive/wave-60-4-xor-quotient-dynamics/PROOF.md) | W60.4 | ✅ | [✓](review/reports/wave-60-4.md) |
| **333.** | [Exact minimum cyclic-swap distance in near-linear time](bijections-and-methods/wave-35-4-circular-adjacent-swap-distance/PROOF.md) | W35.4 | ⚙️ | [✓](review/reports/wave-35-4.md) |
| **333.** | [Face numbers of comb order polytopes by iterated pyramids](bijections-and-methods/wave-45-1-comb-order-polytope-face-lattice/PROOF.md) | W45.1 | ⬜ | [✓](review/reports/wave-45-1.md) |
| **336.** | [Letac’s question for short progressions with one distant point](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/probability/PROOF.md) | R183 | 🖥️ | - |
| **337.** | [Uniform asymptotics for the linear tail of random LIS length](results/enumerative-combinatorics/wave-12-8-linear-lis-tail/PROOF.md) | W12.8 | ⬜ | [✓](review/reports/wave-12-8.md) |
| **337.** | [A uniform Hankel positivity window for long forbidden patterns](partials/wave-6-3-stieltjes-positivity-long-patterns/PROOF.md) | W6.3 | ⚙️ | [✓](review/reports/wave-6-3.md) |
| **337.** | [The largest caterpillar in a uniform unlabelled tree](partials/wave-47-6-caterpillar-deletion-crt/PROOF.md) | W47.6 | ⚙️ | [✓](review/reports/wave-47-6.md) |
| **337.** | [Robust chromatic numbers with prescribed factor values](results/graphs-and-algorithms/wave-56-6-robust-chromatic-prescribed-unions/PROOF.md) | W56.6 | ⚙️ | [✓](review/reports/wave-56-6.md) |
| **337.** | [The smallest missing fringe subtree in a uniform unordered tree](self-posed/wave-46-6-universal-fringe-coverage-unordered-trees/PROOF.md) | W46.6 | ⚙️ | [✓](review/reports/wave-46-6.md) |
| **342.** | [Asymptotics for seaweeds of fixed index or fixed defect](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/enumeration/SEAWEEDS.md) | R182 | ⬜ | - |
| **343.** | [The greedy one-common-bit sequence is a permutation](results/enumerative-combinatorics/wave-60-2-one-common-bit-greedy-permutation/PROOF.md) | W60.2 | ⬜ | [✓](review/reports/wave-60-2.md) |
| | <a name="t10-solid-scoped-contributions"></a>**Tier 10. Solid scoped contributions** (21) | | | |
| **344.** | [Stronger obstructions for divisor-word witnesses](partials/wave-60-8-mo372973-divisor-word-growth/PROOF.md) | W60.8 | ⬜ | [✓](review/reports/wave-60-8.md) |
| **345.** | [Four inputs do not determine the domatic-game union invariants](results/graphs-and-algorithms/wave-54-5-domatic-union-invariants/PROOF.md) | W54.5 | 🟡 | [✓](review/reports/wave-54-5.md) |
| **345.** | [Convex polyomino projections do not determine rook polynomials](results/enumerative-combinatorics/wave-34-8-rook-polynomial-projections/PROOF.md) | W34.8 | 🟡 | [✓](review/reports/wave-34-8.md) |
| **345.** | [The specified dodecahedral tiling of Euclidean space is impossible](bijections-and-methods/wave-55-4-dodecahedral-tiling-spherical-remetricization/PROOF.md) | W55.4 | ⬜ | [✓](review/reports/wave-55-4.md) |
| **348.** | [A direct statistic for the middle two Springer deformations](bijections-and-methods/wave-13-2-springer-parity-deformations/PROOF.md) | W13.2 | ⬜ | [✓](review/reports/wave-13-2.md) |
| **348.** | [Exact track algorithms for restricted permutations](bijections-and-methods/wave-35-3-restricted-permutations-track-algorithms/PROOF.md) | W35.3 | ⚙️ | [✓](review/reports/wave-35-3.md) |
| **348.** | [Every lattice of height at most three has a left-linear NCI construction](self-posed/wave-40-2-height-three-lattices-left-linear-nci/PROOF.md) | W40.2 | ⚙️ | [✓](review/reports/wave-40-2.md) |
| **351.** | [Weak-outerstring independent set is W\[1\]-hard in the number of holes](partials/wave-16-3-weak-outerstring-hole-hardness/PROOF.md) | W16.3 | ⚙️ | [✓](review/reports/wave-16-3.md) |
| **351.** | [The one-hole classification for weights on an arithmetic progression](results/number-theory-and-additive/wave-48-7-consecutive-weight-spectra/PROOF.md) | W48.7 | 🟡 | [✓](review/reports/wave-48-7.md) |
| **351.** | [Descent rationality for finitely based proper Catalan-word classes](results/enumerative-combinatorics/wave-11-bp-catalan-descent-panel/PROOF.md) | W11.B' | ⬜ | [✓](review/reports/wave-11-bp.md) |
| **351.** | [The first three binary nice-position conjectures](results/enumerative-combinatorics/wave-50-4-binary-clustered-nice-position-counts/PROOF.md) | W50.4 | ⚙️ | [✓](review/reports/wave-50-4.md) |
| **355.** | [Loss of positivity after dividing a difference of Gaussian products](results/enumerative-combinatorics/wave-44-3-gaussian-quotient-counterexamples/PROOF.md) | W44.3 | 🟢 | [✓](review/reports/wave-44-3.md) |
| **356.** | [Local complexity of triangle-seeded Ammann–Beenker iterates](results/discrete-geometry-and-tilings/wave-53-5-ammann-beenker-uniform-flc/PROOF.md) | W53.5 | ⬜ | [✓](review/reports/wave-53-5.md) |
| **356.** | [The exact extremizers for Cayley completion and Cayley edit distance](results/graphs-and-algorithms/wave-17-3-cayley-completion-extremizers/PROOF.md) | W17.3 | 🟡 | [✓](review/reports/wave-17-3.md) |
| **356.** | [Superpolynomially many inputs in balanced upper-set recursion](results/posets-and-topology/wave-42-3-balanced-poset-memoization/PROOF.md) | W42.3 | ⬜ | [✓](review/reports/wave-42-3.md) |
| **356.** | [A polynomial whose unit-distance graph has chromatic number four](results/graphs-and-algorithms/wave-43-3-four-chromatic-polynomial-curve/PROOF.md) | W43.3 | 🖥️ | [✓](review/reports/wave-43-3.md) |
| **360.** | [Counting unlabeled graphs without complementary neighborhoods](results/graphs-and-algorithms/wave-10-1-gessel-noncomplementary-unlabeled/PROOF.md) | W10.1 | ⚙️ | [✓](review/reports/wave-10-1.md) |
| **360.** | [The exact lattice-point spectrum of a rotated integer-side square](results/discrete-geometry-and-tilings/wave-46-4-rotated-square-lattice-spectrum/PROOF.md) | W46.4 | ⚙️ | [✓](review/reports/wave-46-4.md) |
| **362.** | [Inverse-Gray sequence graphs are planar with treewidth at most three](self-posed/wave-57-6-inverse-gray-sequence-graph-planarity/PROOF.md) | W57.6 | ⚙️ | [✓](review/reports/wave-57-6.md) |
| **362.** | [Toroidal ribbon height parity is controlled by Fourier twists](self-posed/wave-49-6-toroidal-ribbon-height-parity/PROOF.md) | W49.6 | ⚙️ | [✓](review/reports/wave-49-6.md) |
| **364.** | [Letac’s three-point problem with smaller reduced gap four](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/probability/spacing-four.md) | R184 | 🖥️ | - |
| | <a name="t11-specialized-completions-and-partials"></a>**Tier 11. Specialized completions and partials** (26) | | | |
| **365.** | [Noncomplete graphs with all prescribed neighborhood color classes](results/graphs-and-algorithms/wave-46-1-neighborhood-color-class/PROOF.md) | W46.1 | 🟡 | [✓](review/reports/wave-46-1.md) |
| **366.** | [A domination bound for identifying codes beyond trees](results/graphs-and-algorithms/wave-24-5-identifying-codes-bipartite-domination/PROOF.md) | W24.5 | ⚙️ | [✓](review/reports/wave-24-5.md) |
| **367.** | [Up to seven vertices per substitution template](partials/wave-2-4-directed-p4-seven-templates/PROOF.md) | W2.4 | 🖥️ | [✓](review/reports/wave-2-4.md) |
| **367.** | [Sharp cycle-parity growth at a fixed weak-dual leaf count](partials/wave-54-4-weak-dual-leaf-cycle-ratios/PROOF.md) | W54.4 | ⬜ | [✓](review/reports/wave-54-4.md) |
| **367.** | [Linear modulus error for semimagic permutation length](partials/wave-54-1-semimagic-quadratic-modulus-error/PROOF.md) | W54.1 | ⚙️ | [✓](review/reports/wave-54-1.md) |
| **370.** | [The exact extremizers of prime-field subset parity bias](self-posed/wave-45-4-parity-bias-exact-extremizers/PROOF.md) | W45.4 | ⬜ | [✓](review/reports/wave-45-4.md) |
| **371.** | [A uniform triangular prism needs five integer coordinates](results/discrete-geometry-and-tilings/wave-52-8-uniform-triangular-prism-minimum-dimension/PROOF.md) | W52.8 | ✅ | [✓](review/reports/wave-52-8.md) |
| **372.** | [Which graded sets admit a symmetric interval enumerator?](results/posets-and-topology/wave-53-8-schur-positive-interval-posets/PROOF.md) | W53.8 | ⬜ | [✓](review/reports/wave-53-8.md) |
| **373.** | [The sharp fixed-size error for two-sided permutation-subset orbits](results/enumerative-combinatorics/wave-13-6-two-sided-permutation-orbit-asymptotics/PROOF.md) | W13.6 | ⬜ | [✓](review/reports/wave-13-6.md) |
| **373.** | [Mean crossword rook counts through intermediate density](results/enumerative-combinatorics/wave-32-2-sparse-crossword-rooks-supercritical/PROOF.md) | W32.2 | 🖥️ | [✓](review/reports/wave-32-2.md) |
| **373.** | [Exact enumeration and growth of binary simultaneous cores](results/enumerative-combinatorics/wave-46-7-dyadic-simultaneous-core-counts/PROOF.md) | W46.7 | ⚙️ | [✓](review/reports/wave-46-7.md) |
| **376.** | [A limiting density for Wiesner’s pair-labelled graphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/pairs/PROOF.md) | R185 | ⬜ | - |
| **377.** | [Crown gamma vectors cannot be face vectors of flag complexes](results/posets-and-topology/wave-17-6-crown-gamma-complex-obstruction/PROOF.md) | W17.6 | 🟡 | [✓](review/reports/wave-17-6.md) |
| **377.** | [Order 12 for every size in Burcroff–Defant Question 7.1](results/graphs-and-algorithms/wave-54-2-strong-avoidance-order-12/PROOF.md) | W54.2 | ⚙️ | [✓](review/reports/wave-54-2.md) |
| **377.** | [A sharper first-moment exponent for LIS multiplicity](results/enumerative-combinatorics/wave-37-2-lis-multiplicity-upper-exponent/PROOF.md) | W37.2 | ⬜ | [✓](review/reports/wave-37-2.md) |
| **380.** | [A curvature criterion for the discrete quantitative Helly problem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/curved.md) | P9e | ⬜ | - |
| **381.** | [Permuted square dot products over rings and the exact field threshold](results/number-theory-and-additive/wave-48-6-permuted-squares-all-residues/PROOF.md) | W48.6 | 🖥️ | [✓](review/reports/wave-48-6.md) |
| **381.** | [Minimum-swap grouping is NP-complete with one scattered symbol](self-posed/wave-47-5-grouping-one-scattered-symbol/PROOF.md) | W47.5 | ⚙️ | [✓](review/reports/wave-47-5.md) |
| **383.** | [Nonrepetitive coloring polynomials for trees of diameter at most five](partials/wave-12-3-nonrepetitive-diameter-five/PROOF.md) | W12.3 | ⚙️ | [✓](review/reports/wave-12-3.md) |
| **384.** | [Crowding vanishing and the size-excess-two top coefficient](projects/speyer-g-polynomial-and-panzer-n2/proofs/crowding.md) | P2k | ⚙️ | [✓](review/reports/p2k.md) |
| **384.** | [Composite graded fillers and prime-carry congruences](projects/sarkozy-sos-problem-7-1/mixed-sign-composite-graded-fillers.md) | P3f | ⚙️ | [✓](review/reports/p3f.md) |
| **386.** | [A quadratic-time recurrence for alternating doubled multisets](results/enumerative-combinatorics/wave-33-8-strict-alternating-doubled-multisets/PROOF.md) | W33.8 | ⚙️ | [✓](review/reports/wave-33-8.md) |
| **386.** | [A faster exact recursion for parity-alternating 321- and 123-avoiders](results/enumerative-combinatorics/wave-43-7-parity-alternating-321-avoiders/PROOF.md) | W43.7 | ⚙️ | [✓](review/reports/wave-43-7.md) |
| **388.** | [A lower bound of two ninths for de Bruijn–Erdős words](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/cross/words.md) | R187 | ⬜ | - |
| **389.** | [Two-ray, line-color and interface proof tools](projects/speyer-g-polynomial-and-panzer-n2/exact-tools/README.md) | P2i | ⚙️ | [✓](review/reports/p2i.md) |
| **389.** | [Binary rank-seven quintic in specified triangle patterns](projects/speyer-g-polynomial-and-panzer-n2/rank-seven-conditional/README.md) | P2j | 🖥️ | [✓](review/reports/p2j.md) |
| | <a name="t12-focused-refinements"></a>**Tier 12. Focused refinements** (28) | | | |
| **391.** | [A formal-power-series proof of de Bruijn's Stirling coefficient identity](bijections-and-methods/wave-9-1-gessel-de-bruijn-formal-proof/PROOF.md) | W9.1 | ⚙️ | [✓](review/reports/wave-9-1.md) |
| **392.** | [A noninductive proof of the unique-disjointness rectangle bound](bijections-and-methods/wave-10-6-unique-disjointness-noninductive/PROOF.md) | W10.6 | ⚙️ | [✓](review/reports/wave-10-6.md) |
| **392.** | [An involutive proof of the two-antichain proper-merging formula](bijections-and-methods/wave-13-1-antichain-merging-involution/PROOF.md) | W13.1 | ⬜ | [✓](review/reports/wave-13-1.md) |
| **392.** | [Three explicit descent-preserving bijections for Catalan words](bijections-and-methods/wave-11-g-catalan-2018-descent-bijections/PROOF.md) | W11.G | ⚙️ | [✓](review/reports/wave-11-g.md) |
| **392.** | [Lattice polygons as lattice points in double pyramids](bijections-and-methods/wave-52-7-polygon-lattice-double-pyramids/PROOF.md) | W52.7 | ⚙️ | [✓](review/reports/wave-52-7.md) |
| **396.** | [Exact p-adic image probability under two subgroup constraints](results/algebra-and-coding/wave-53-4-sato-haar-matrix-subgroups/PROOF.md) | W53.4 | ⚙️ | [✓](review/reports/wave-53-4.md) |
| **396.** | [The pointwise sign of the odd-power cosine convolution](results/analysis-probability-and-optimization/wave-34-4-discrete-cosine-convolution-sign/PROOF.md) | W34.4 | ⚙️ | [✓](review/reports/wave-34-4.md) |
| **398.** | [Periodic mixtures for every rectangular rotation coding](partials/wave-55-7-rectangle-coding-periodic-mixtures/PROOF.md) | W55.7 | ⚙️ | [✓](review/reports/wave-55-7.md) |
| **398.** | [Short exchanges for even extremal path partitions](partials/wave-16-7-even-extremal-path-partitions/PROOF.md) | W16.7 | ⬜ | [✓](review/reports/wave-16-7.md) |
| **398.** | [Sharp linear bounds for equilateral subgroups of geodesic tori](partials/wave-14-7-equilateral-torus-subgroups/PROOF.md) | W14.7 | ⚙️ | [✓](review/reports/wave-14-7.md) |
| **401.** | [Exposed weight fibers: positivity is equivalent to being a join](partials/wave-15-4-weighted-ehrhart-exposed-fibers/PROOF.md) | W15.4 | ⚙️ | [✓](review/reports/wave-15-4.md) |
| **401.** | [Non-D-finiteness for weighted (4321,4231)-avoiding involutions](results/enumerative-combinatorics/wave-20-4-involutions-4321-4231-non-d-finite/PROOF.md) | W20.4 | ⬜ | [✓](review/reports/wave-20-4.md) |
| **403.** | [Pair-labelled graphs with small local nonedge matchings](partials/wave-49-4-pair-labelled-graph-edge-bounds/PROOF.md) | W49.4 | ⚙️ | [✓](review/reports/wave-49-4.md) |
| **403.** | [A 4/3 obstruction to multiplicative equitable coloring](partials/wave-18-2-equitable-block-graph-four-thirds/PROOF.md) | W18.2 | ⚙️ | [✓](review/reports/wave-18-2.md) |
| **405.** | [The full fixed-point law of a nearly increasing permutation](self-posed/wave-31-6-near-increasing-fixed-point-law/PROOF.md) | W31.6 | ⚙️ | [✓](review/reports/wave-31-6.md) |
| **405.** | [Strongly balanced graphs of logarithmic girth at fixed sparse density](self-posed/wave-48-3-many-strongly-balanced-graphs/PROOF.md) | W48.3 | ⬜ | [✓](review/reports/wave-48-3.md) |
| **405.** | [A sharp count and parity correction for reverse-complement windows](self-posed/wave-49-3-reverse-complement-window-probability/PROOF.md) | W49.3 | ⬜ | [✓](review/reports/wave-49-3.md) |
| **405.** | [The constant 1/8 for 321-avoiding two-level alpha-comb extensions](results/enumerative-combinatorics/wave-32-5-alpha-comb-two-level-321-asymptotic/PROOF.md) | W32.5 | ⚙️ | [✓](review/reports/wave-32-5.md) |
| **409.** | [The Hopkins–Weiler hill inequality: when it is strict](results/graphs-and-algorithms/wave-5-5-poset-hill-strictness/PROOF.md) | W5.5 | ⚙️ | [✓](review/reports/wave-5-5.md) |
| **409.** | [Generating functions and roots of semipermutation Eulerian numbers](results/enumerative-combinatorics/wave-37-8-semipermutation-eulerian-transform/PROOF.md) | W37.8 | ⚙️ | [✓](review/reports/wave-37-8.md) |
| **409.** | [A direct formula for XOR triples of upper binary intervals](results/number-theory-and-additive/wave-44-2-dyadic-xor-interval-correlation/PROOF.md) | W44.2 | ⬜ | [✓](review/reports/wave-44-2.md) |
| **412.** | [A linear lower bound for the word version of de Bruijn–Erdős](partials/wave-35-6-de-bruijn-erdos-for-words-linear/PROOF.md) | W35.6 | ⬜ | [✓](review/reports/wave-35-6.md) |
| **412.** | [Dense unlabelled graphs with a prescribed number of components](partials/wave-48-4-dense-unlabelled-graphs-components/PROOF.md) | W48.4 | ⚙️ | [✓](review/reports/wave-48-4.md) |
| **412.** | [Sharp certificate and atlas tradeoffs for product posets](partials/wave-17-4-poset-grid-atlas-tradeoff/PROOF.md) | W17.4 | ⚙️ | [✓](review/reports/wave-17-4.md) |
| **415.** | [A period-two atom of length twelve (in fact, a pair)](partials/wave-12-2-fundamental-period-two-counterexample/PROOF.md) | W12.2 | 🟡 | [✓](review/reports/wave-12-2.md) |
| **415.** | [The Ahlswede–Cai–Zhang formula for intersection sizes 3 to 12](partials/wave-36-3-uniform-cross-intersections-through-twelve/PROOF.md) | W36.3 | 🖥️ | [✓](review/reports/wave-36-3.md) |
| **417.** | [The extremal and near-extremal cross-exact-one pairs](self-posed/wave-34-5-cross-one-extremizers/PROOF.md) | W34.5 | ⚙️ | [✓](review/reports/wave-34-5.md) |
| **417.** | [The first correction for grid permutations preserving no adjacency](self-posed/wave-60-3-directed-grid-overlap-sharp-asymptotics/PROOF.md) | W60.3 | ⚙️ | [✓](review/reports/wave-60-3.md) |
| | <a name="t13-narrow-exact-results"></a>**Tier 13. Narrow exact results** (15) | | | |
| **419.** | [Bounded signed displacement admits no higher R-match](results/enumerative-combinatorics/wave-10-7-signed-displacement-no-pop-match/PROOF.md) | W10.7 | ⚙️ | [✓](review/reports/wave-10-7.md) |
| **419.** | [An exact two-rank formula for the number of odd descent-set counts](results/enumerative-combinatorics/wave-34-3-descent-set-odd-count/PROOF.md) | W34.3 | ⚙️ | [✓](review/reports/wave-34-3.md) |
| **419.** | [The asymptotic for doubly alternating permutations](results/enumerative-combinatorics/wave-34-7-doubly-alternating-asymptotic/PROOF.md) | W34.7 | ⚙️ | [✓](review/reports/wave-34-7.md) |
| **422.** | [The domination number of C(269;1,12) is 56](results/graphs-and-algorithms/wave-49-8-circulant-jump12-exact-on-4-mod-5/PROOF.md) | W49.8 | 🖥️ | [✓](review/reports/wave-49-8.md) |
| **422.** | [The exact multiset dimension of height-four king strips](results/graphs-and-algorithms/wave-52-5-king-strips-height-four/PROOF.md) | W52.5 | 🖥️ | [✓](review/reports/wave-52-5.md) |
| **422.** | [A circulant that stays nonsingular after any vertex deletion](results/graphs-and-algorithms/wave-35-7-adjacency-determinant-every-vertex/PROOF.md) | W35.7 | ⚙️ | [✓](review/reports/wave-35-7.md) |
| **425.** | [Counting fixed points of the double fundamental bijection](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/diophantine/period-two.md) | R188 | ⚙️ | - |
| **426.** | [No single poset pattern counts marked ternary compositions](results/enumerative-combinatorics/wave-10-8-ternary-composition-levels-no-pop/PROOF.md) | W10.8 | ⬜ | [✓](review/reports/wave-10-8.md) |
| **427.** | [Closed-form local multiset dimension of bare theta graphs](results/graphs-and-algorithms/wave-52-4-bicyclic-local-multiset/PROOF.md) | W52.4 | 🖥️ | [✓](review/reports/wave-52-4.md) |
| **427.** | [Minimizing bipartite list-edge-coloring counts by opposite nesting](self-posed/wave-58-2-oppositely-nested-vertex-palettes/PROOF.md) | W58.2 | ⬜ | [✓](review/reports/wave-58-2.md) |
| **429.** | [An exact recurrence for Williams's cyclic edge labels](results/enumerative-combinatorics/wave-53-2-williams-cyclic-labelings/PROOF.md) | W53.2 | ⚙️ | [✓](review/reports/wave-53-2.md) |
| **429.** | [The four-record enumerator of alternating permutations](results/enumerative-combinatorics/wave-56-1-four-records-on-alternating-permutations/PROOF.md) | W56.1 | ⚙️ | [✓](review/reports/wave-56-1.md) |
| **429.** | [Balanced binary arrays: asymptotic with its first correction](results/enumerative-combinatorics/wave-12-7-six-column-margins/PROOF.md) | W12.7 | ⚙️ | [✓](review/reports/wave-12-7.md) |
| **429.** | [Mean counts of 132 and 312 patterns in (12;1→3)-avoiders](results/enumerative-combinatorics/wave-51-1-fu-yang-arrow-avoider-triple-series/PROOF.md) | W51.1 | ⚙️ | [✓](review/reports/wave-51-1.md) |
| **433.** | [Which composition ideals have the same subword enumerator?](self-posed/wave-32-1-composition-ideal-enumerator-classification/PROOF.md) | W32.1 | ⚙️ | [✓](review/reports/wave-32-1.md) |
| | <a name="t14-companions-and-limited-advances"></a>**Tier 14. Companions and limited advances** (18) | | | |
| **434.** | [Barriers to local repair](projects/colorful-convex-partitions/19-characteristic-barrier.md) | P1f | 🖥️ | [✓](review/reports/p1f.md) |
| **435.** | [Granvik's odd-column row sums have sixteen or seventeen zeros](results/number-theory-and-additive/wave-57-7-granvik-odd-row-sums/PROOF.md) | W57.7 | ⬜ | [✓](review/reports/wave-57-7.md) |
| **435.** | [Signed Eulerian subgraphs of two directed Hamiltonian cycles](partials/wave-6-5-hamiltonian-eulerian-exact-mean/PROOF.md) | W6.5 | ⚙️ | [✓](review/reports/wave-6-5.md) |
| **435.** | [Finite extremal obstructions for the distinguishing index](partials/wave-49-7-distinguishing-index-extremal-core/PROOF.md) | W49.7 | 🖥️ | [✓](review/reports/wave-49-7.md) |
| **438.** | [Exact enumeration of the size-five equal-line-sum triangular arrays](results/enumerative-combinatorics/wave-12-5-triangular-arrays-exact/PROOF.md) | W12.5 | ⚙️ | [✓](review/reports/wave-12-5.md) |
| **438.** | [Complex minimum semidefinite rank 15 for the STS(9) incidence graph](results/graphs-and-algorithms/wave-32-8-deaett-hall-affine-plane-minimum-rank/PROOF.md) | W32.8 | ⚙️ | [✓](review/reports/wave-32-8.md) |
| **438.** | [The common points of many pencils of lines](results/discrete-geometry-and-tilings/wave-47-1-common-points-of-pencils/PROOF.md) | W47.1 | ⬜ | [✓](review/reports/wave-47-1.md) |
| **441.** | [The maximum letter at position j of the least necklace rotation](bijections-and-methods/wave-44-7-necklace-fixed-max-position/PROOF.md) | W44.7 | ⚙️ | [✓](review/reports/wave-44-7.md) |
| **441.** | [The dyadic block formula and the A078121 row identity](bijections-and-methods/wave-50-1-non-squashing-dyadic-row-polynomials/PROOF.md) | W50.1 | ⚙️ | [✓](review/reports/wave-50-1.md) |
| **441.** | [Real-rooted order polytopes of layered posets with matching gaps](partials/wave-7-7-graded-poset-matching-gaps-real-roots/PROOF.md) | W7.7 | ⬜ | [✓](review/reports/wave-7-7.md) |
| **441.** | [Sparse exact-size homology sectors on the square torus](results/posets-and-topology/wave-47-4-sparse-homology-sectors-of-torus/PROOF.md) | W47.4 | ⬜ | [✓](review/reports/wave-47-4.md) |
| **445.** | [The sharp four-special-direction threshold over prime-power fields](self-posed/wave-20-5-four-special-directions-prime-powers/PROOF.md) | W20.5 | 🖥️ | [✓](review/reports/wave-20-5.md) |
| **445.** | [Finite-size reversal in the Mallows fixed-point curve](self-posed/wave-49-5-mallows-odd-finite-nonmonotonicity/PROOF.md) | W49.5 | ⬜ | [✓](review/reports/wave-49-5.md) |
| **447.** | [Complete finite matroid replays](projects/speyer-g-polynomial-and-panzer-n2/finite/AUDIT.md) | P2l | 🖥️ | [✓](review/reports/p2l.md) |
| **447.** | [Quartic finite lifts, protected fillers and repair obstructions](projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-universal-clean-lift.md) | P3g | 🖥️ | [✓](review/reports/p3g.md) |
| **449.** | [Integral diagonal forms for powers of the shifted ribbon transition](self-posed/wave-39-3-ribbon-transition-integral-powers/PROOF.md) | W39.3 | ⚙️ | [✓](review/reports/wave-39-3.md) |
| **449.** | [The V-poset product has nonnegative integer coefficients](partials/wave-4-7-v-poset-general-positivity/PROOF.md) | W4.7 | ⚙️ | [✓](review/reports/wave-4-7.md) |
| **451.** | [Verifying split-graph hardness for connected vertex orderings](results/graphs-and-algorithms/wave-41-7-sweepout-counting-hardness/PROOF.md) | W41.7 | ⚙️ | [✓](review/reports/wave-41-7.md) |
<!-- generated:ranking:end -->

---

### Results by field

Each field covers both collections, including project chapters, partial results and follow-ups.

<!-- generated:fields:begin -->
| Field | Results | Methods | Partials | Self-posed | Project groups | Total |
|---|---:|---:|---:|---:|---:|---:|
| [**Permutations, Words & Enumeration**](integration/fields/enumerative-combinatorics.md) | 54 | 7 | 10 | 14 | 1 | **86** |
| [**Graphs, Algorithms & Games**](integration/fields/graphs-and-algorithms.md) | 55 | 2 | 26 | 9 | 9 | **101** |
| [**Discrete Geometry & Tilings**](integration/fields/discrete-geometry-and-tilings.md) | 23 | 3 | 10 | 5 | 18 | **59** |
| [**Posets, Set Systems & Topology**](integration/fields/posets-and-topology.md) | 15 | 3 | 12 | 4 | 20 | **54** |
| [**Number Theory & Additive Combinatorics**](integration/fields/number-theory-and-additive.md) | 20 | 1 | 10 | 3 | 18 | **52** |
| [**Algebra & Coding**](integration/fields/algebra-and-coding.md) | 13 | 1 | 7 | 6 | 11 | **38** |
| [**Analysis, Probability & Optimization**](integration/fields/analysis-probability-and-optimization.md) | 20 | 0 | 8 | 5 | 28 | **61** |
| **Total** | 200 | 17 | 83 | 46 | 105 | **451** |
<!-- generated:fields:end -->

---

### Project ranking

Project titles open the full chapter lists. The final column links to the leading proof. See [the project comparisons](integration/PROJECTS.md) for the reasoning behind the order.

<!-- generated:projects:begin -->
| Project | ID | Chapters | Highest rank |
|---|---|---:|---:|
| **1.** [**Monotone subsequences of walks**](integration/projects/P5.md) | [P5](integration/projects/P5.md) | 7 | [P5a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/logarithms.md) (#1) |
| **2.** [**Fractional Brownian persistence and conditioning**](integration/projects/P4.md) | [P4](integration/projects/P4.md) | 11 | [P4b](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/IFBM.md) (#6) |
| **3.** [**Linear extensions and order polytopes**](integration/projects/P6.md) | [P6](integration/projects/P6.md) | 10 | [P6a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/entropy.md) (#10) |
| **4.** [**Random sandpiles and Smith laws**](integration/projects/P8.md) | [P8](integration/projects/P8.md) | 5 | [P8a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/window.md) (#11) |
| **4.** [**Brownian ranks and first passage**](integration/projects/P10.md) | [P10](integration/projects/P10.md) | 8 | [P10c](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/ranks.md) (#13) |
| **6.** [**Extremal booksize**](integration/projects/P7.md) | [P7](integration/projects/P7.md) | 9 | [P7a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/deficit/PROOF.md) (#16) |
| **7.** [**Prime supports and deletion thresholds**](integration/projects/P16.md) | [P16](integration/projects/P16.md) | 2 | [P16a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/support/PROOF.md) (#8) |
| **7.** [**Discrepancy of digital and hybrid sequences**](integration/projects/P15.md) | [P15](integration/projects/P15.md) | 7 | [P15c](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/netlower/general.md) (#14) |
| **9.** [**Sárközy–Sós representation counts**](integration/projects/P3.md) | [P3](integration/projects/P3.md) | 7 | [P3a](projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) (#24) |
| **10.** [**Divisors in intervals**](integration/projects/P11.md) | [P11](integration/projects/P11.md) | 3 | [P11a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ford/PROOF.md) (#21) |
| **10.** [**Quantitative Helly numbers**](integration/projects/P9.md) | [P9](integration/projects/P9.md) | 5 | [P9a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/all.md) (#21) |
| **12.** [**Random polynomial critical points**](integration/projects/P12.md) | [P12](integration/projects/P12.md) | 2 | [P12a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/weyl/PROOF.md) (#30) |
| **13.** [**Random matching counts modulo integers**](integration/projects/P14.md) | [P14](integration/projects/P14.md) | 5 | [P14a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/PROOF.md) (#49) |
| **13.** [**Colorful convex partitions**](integration/projects/P1.md) | [P1](integration/projects/P1.md) | 7 | [P1a](projects/colorful-convex-partitions/02-prime-groups.md) (#46) |
| **15.** [**Speyer coefficients and Panzer identities**](integration/projects/P2.md) | [P2](integration/projects/P2.md) | 11 | [P2a](projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md) (#58) |
| **16.** [**High dimensional Poisson cells**](integration/projects/P17.md) | [P17](integration/projects/P17.md) | 3 | [P17a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/poisson/poisson.md) (#87) |
| **16.** [**Coplanarity on smooth manifolds**](integration/projects/P13.md) | [P13](integration/projects/P13.md) | 3 | [P13a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/extremal/six.md) (#64) |
<!-- generated:projects:end -->

---

### Review status

<!-- generated:review-status:begin -->
**253** VERIFIED | **6** SCOPE-CHANGED | **4** VERIFIED-AFTER-REPAIR
<!-- generated:review-status:end -->

These counts cover ranked contributions only. [Three entries were set aside after review](integration/COMPARISON.md#unranked-entries). The [review protocol](review/README.md) and [ledger](review/LEDGER.md) describe the checks behind the 266 reports. A pending entry has no repository verdict. See the [formalization guide](formalization/SCOPES.md) for what Lean checks.

### Replaying the checks

For the original collection, install the dependencies and run the replay script in a clean checkout. Use a separate output file to keep the recorded baseline intact.

~~~bash
python3 -m pip install -r review/requirements.txt
bash review/tools/replay_all.sh /tmp/kiwi-replay.tsv
~~~

Compare the output with the [original baseline](review/replay-baseline.tsv) and [archive requests](review/ARCHIVE-REQUESTS.md). A successful run only records that a script finished. For December work, follow the instructions in the linked drafts. The combined replay audit is pending.

---

## Why this repository exists & how it was built

I started running experiments to test new AI models' capabilities on open mathematical problems — primarily developing and internally refereeing proofs with **GPT-6.2** agents through my personal **Dot** since its release in Europe — and the collection simply grew too large and interesting not to share publicly in case parts of it help move mathematics forward. I first tried researching a few difficult problems in depth, which became the three multi-theorem projects, and afterwards launched a campaign that optimized for breadth, which produced the standalone results.

Rigorous pruning, prior-art/scope triage, and repository organization and documentation were performed with **Gemini 4 Neon** (backed by dedicated literature and hold-resolution reviews), followed by strict multi-pass pre-release scrutiny by a **Dot (GPT-6.2)** agent (mathematical correctness and live replay verification across all 3 projects and the 134 standalone entries then on the main shelf) to verify the correctness and integrity of the repository. Earlier work I contributed under `@aadrianvv` to Cinna Davis's [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) is **not** copied or double-counted in this repository.

The December research campaign is labelled **Astra 6.3**. Campaign names describe the collections. The [combined release plan](integration/README.md) records provenance and proposed paths. On this branch, the [original catalog](catalog.tsv) and [original ranking](RANKING.md) still describe the earlier release. New titles link to the [frozen December drafts](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research).

---

## License

Proofs and text are released under **CC BY 4.0**. Code and verification scripts are released under **MIT**. See [LICENSE](LICENSE).

[Methodology](METHODOLOGY.md) | [Exclusions](EXCLUSIONS.md)
