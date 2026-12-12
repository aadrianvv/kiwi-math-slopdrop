# kiwi-math-slopdrop

**[All results by rank](#all-results-by-rank) · [17 projects](#project-ranking) · [Fields](#results-by-field) · [Review status](#review-status) · [Ranking with explanations](integration/RANKING.md)**

A collection of AI-assisted proposed proofs, counterexamples and partial results in discrete mathematics, probability, analysis and related fields. Maintained by **Adrián Vázquez** ([@aadrianvv](https://github.com/aadrianvv)).

> [!IMPORTANT]
> **Combined ranking preview · 12 December 2026.** This branch lists **454 contributions**. The original 266 have repository AI review reports. The **188 December drafts are pending review** and have no claimed Lean coverage. That includes all ten signature results and 19 of the top 20. Rankings estimate mathematical impact assuming the stated claims hold. Repository review is separate from peer review and formal verification.
>
> P2g and P2h have open gaps. For Wave 24.6 the review refuted the cone, wheel and fan claims. Only the surviving multipartite result receives credit. Please report gaps, counterexamples or earlier work by ID.

The original release was developed primarily with **GPT-6.2**. The December campaign is labelled **Astra 6.3**. These labels identify collections. Individual proofs can involve several models and contributors. See the [integration plan](integration/README.md) and [full ranking data](integration/ranking.tsv) for provenance and proposed paths.

## Release overview

The proposed catalog has **347 standalone entries and 17 projects**. The projects contribute 107 ranked chapters, bringing the total to 454. Related chapters can address different parts of the same question. The [original catalog](catalog.tsv) and [original ranking](RANKING.md) still describe the earlier release. December titles open the [research snapshot](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research) while files await migration.

<!-- generated:overview:begin -->
| Collection | Original records | Added records | Combined records | Ranked contributions |
|---|---:|---:|---:|---:|
| Deep multi-theorem projects | 3 | 14 | 17 | 107 |
| Results on externally posed problems | 152 | 49 | 201 | 201 |
| Requested proofs, bijections and algorithms | 16 | 1 | 17 | 17 |
| Partial theorems | 42 | 41 | 83 | 83 |
| Self-posed follow-ups | 31 | 15 | 46 | 46 |
| **Total** | 244 | 120 | 364 | 454 |
<!-- generated:overview:end -->

## Browse by tier

Start with [the ten signature results](#t1-signature-results). The first three tiers distinguish contributions above the original flagship threshold. The remaining tiers retain the earlier standards. The [decision notes](integration/COMPARISON.md) explain close placements and the [project ranking](#project-ranking) gives each project one place.

<!-- generated:rank-bands:begin -->
| Tier | Places | Rows | Pending review | No Lean | 🟡 | 🟢 | ✅ |
|---|---:|---:|---:|---:|---:|---:|---:|
| [T1. Signature results](#t1-signature-results) | 1–10 | 10 | 10 | 10 | 0 | 0 | 0 |
| [T2. Landmark results](#t2-landmark-results) | 11–20 | 10 | 9 | 9 | 0 | 0 | 1 |
| [T3. Distinguished results](#t3-distinguished-results) | 21–45 | 25 | 24 | 24 | 0 | 0 | 1 |
| [T4. Flagships](#t4-flagships) | 46–97 | 52 | 44 | 44 | 1 | 0 | 7 |
| [T5. Major advances](#t5-major-advances) | 98–170 | 73 | 45 | 53 | 3 | 0 | 17 |
| [T6. Strong general results](#t6-strong-general-results) | 171–234 | 64 | 24 | 44 | 2 | 2 | 16 |
| [T7. Strong scoped advances](#t7-strong-scoped-advances) | 235–266 | 32 | 11 | 23 | 6 | 1 | 2 |
| [T8. Strong specialized results](#t8-strong-specialized-results) | 267–297 | 31 | 9 | 30 | 0 | 0 | 1 |
| [T9. Substantial contributions](#t9-substantial-contributions) | 298–343 | 46 | 7 | 41 | 2 | 1 | 2 |
| [T10. Solid scoped contributions](#t10-solid-scoped-contributions) | 344–364 | 21 | 1 | 16 | 4 | 1 | 0 |
| [T11. Specialized completions and partials](#t11-specialized-completions-and-partials) | 365–392 | 28 | 3 | 25 | 2 | 0 | 1 |
| [T12. Focused refinements](#t12-focused-refinements) | 393–420 | 28 | 0 | 27 | 1 | 0 | 0 |
| [T13. Narrow exact results](#t13-narrow-exact-results) | 421–436 | 16 | 1 | 16 | 0 | 0 | 0 |
| [T14. Companions and limited advances](#t14-companions-and-limited-advances) | 437–454 | 18 | 0 | 18 | 0 | 0 | 0 |
| **Total** | 1–454 | 454 | 188 | 380 | 21 | 5 | 48 |
<!-- generated:rank-bands:end -->

The four formalization columns count whole ranked contributions. **No Lean** includes all pending drafts. Review status overlaps these columns. 🟡 means partial Lean coverage, 🟢 means partial Lean with computer checks completing the argument, and ✅ means full Lean coverage for the ranked scope. See the [Lean scope register](formalization/SCOPES.md).

## All results by rank

An equals sign marks a tie. Two contributions at 2= are followed by 4. At most six can share a place. **R** identifies a December contribution. Where two IDs appear, the second is the project chapter alias. Review links open the original evidence reports.

In the status column, ⬜ means a written proof, ⚙️ means optional bundled checks and 🖥️ means the proof relies on computation. A dash marks an unformalized December draft whose computation role awaits review. See the [original computation register](review/computation-roles.tsv) for details.

<!-- generated:ranking:begin -->
### T1. Signature results

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 1 | [Increasing subsequences of centered walks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/logarithms.md) | R009 · P5a | — | Pending |
| 2= | [Graphical partitions and dominance](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/partitions/PROOF.md) | R007 | — | Pending |
| 2= | [Ahlswede–Cai–Zhang constant union conjecture](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/acz/PROOF.md) | R011 | — | Pending |
| 4= | [Real-root avoidance with iid coefficients](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/kac-iid/PROOF.md) | R033 | — | Pending |
| 4= | [Large holes in even dimensions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/holes/valtr.md) | R052 | — | Pending |
| 6= | [Molchan–Khokhlov integrated persistence](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/IFBM.md) | R024 · P4b | — | Pending |
| 6= | [Multidimensional walks and Brownian restrictions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/universality.md) | R006 · P5d | — | Pending |
| 8 | [Erdős 983(ii), prime supports](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/support/PROOF.md) | R015 · P16a | — | Pending |
| 9 | [One-sided fractional Brownian survival](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/FBM.md) | R020 · P4a | — | Pending |
| 10 | [Linear extensions at every comparability density](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/entropy.md) | R012 · P6a | — | Pending |

### T2. Landmark results

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 11= | [Strict bounds for planar monotone restrictions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/planar-upper.md) | R008 · P5e | — | Pending |
| 11= | [Sandpiles at the connectivity threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/window.md) | R002 · P8a | — | Pending |
| 13 | [Rank persistence limits](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/ranks.md) | R016 · P10c | — | Pending |
| 14= | [Digital net discrepancy lower bounds](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/netlower/general.md) | R065 · P15c | — | Pending |
| 14= | [The Brownian laggard exponent](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/laggard/laggard.md) | R014 · P10a | — | Pending |
| 16 | [Erdős–Rothschild linear edge deficit](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/deficit/PROOF.md) | R023 · P7a | — | Pending |
| 17 | [Extra cube vertices in random spans](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cubespan/PROOF.md) | R042 | — | Pending |
| 18= | [Fishburn–Trotter linear regime](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/sparse.md) | R019 · P6c | — | Pending |
| 18= | [Finite Gaussian Kac polynomials](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/kac/PROOF.md) | R031 | — | Pending |
| 20 | [Every period sequence is realized by a convex rational polytope](results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md) | Wave 3.7 | ✅ | [Reviewed](review/reports/wave-3-7.md) |

### T3. Distinguished results

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 21= | [Uniform quantitative lattice Helly bound](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/all.md) | R005 · P9a | — | Pending |
| 21= | [Ford’s interval-divisor conjecture at eleven divisors](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ford/PROOF.md) | R025 · P11a | — | Pending |
| 23 | [Ehrhart coefficient fluctuations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/ehrhart/PROOF.md) | R001 | — | Pending |
| 24 | [Sárközy–Sós Problem 7.1: when positive weights give constant representation counts](projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) | P3a | ✅ | [Reviewed](review/reports/p3a.md) |
| 25= | [Joint Smith laws at a stopping time](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/hitting.md) | R003 · P8b | — | Pending |
| 25= | [Linear extension counts to relative error](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/polynomial.md) | R018 · P6b | — | Pending |
| 27 | [Increasing subsequences with continuous increments](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/fine.md) | R010 · P5b | — | Pending |
| 28= | [Bipartite sandpile groups](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/PROOF.md) | R092 · P8d | — | Pending |
| 28= | [Fractional Brownian arcsine laws](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/arcsine.md) | R028 · P4e | — | Pending |
| 30 | [Pairing roots and critical points](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/weyl/PROOF.md) | R043 · P12a | — | Pending |
| 31 | [Complex Ginibre critical point fluctuations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/weyl/ginibre.md) | R044 · P12b | — | Pending |
| 32= | [First hitting of a high-dimensional orthant](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/rare.md) | R017 · P10d | — | Pending |
| 32= | [Fractional Brownian meander](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/meander.md) | R026 · P4c | — | Pending |
| 34 | [Ford’s long-interval order problem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ford/order.md) | R029 · P11b | — | Pending |
| 35= | [Limiting law for recursive separable subsequences](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ultra/limit.md) | R013 · P5g | — | Pending |
| 35= | [Zeros of random harmonic polynomials](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/liwei/harmonic.md) | R037 | — | Pending |
| 37= | [Arithmetic decorrelation after exact edge additions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/refresh.md) | R004 · P8c | — | Pending |
| 37= | [Inversions of diffusing particles](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/inversions/inversion.md) | R021 · P10g | — | Pending |
| 39 | [Gaps between sums of two squares](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/squares/PROOF.md) | R078 | — | Pending |
| 40 | [Absorbing wall and excursion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/wall.md) | R027 · P4d | — | Pending |
| 41 | [Strong Bruhat comparability](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/bruhat/PROOF.md) | R034 | — | Pending |
| 42 | [Period sets of words](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/periods/PROOF.md) | R106 | — | Pending |
| 43= | [Ultra-fat-tailed subsequences](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ultra/ultra.md) | R056 · P5f | — | Pending |
| 43= | [First reversal of particle order](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/inversions/reversal.md) | R022 · P10h | — | Pending |
| 45 | [Erdős–Rothschild booksize transitions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/transitions/PROOF.md) | R030 · P7b | — | Pending |

### T4. Flagships

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 46 | [Prime-group colorful partition theorem](projects/colorful-convex-partitions/02-prime-groups.md) | P1a | 🟡 | [Reviewed](review/reports/p1a.md) |
| 47= | [Entropy formula for booksize and induced matchings](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/patterns/PROOF.md) | R032 · P7c | — | Pending |
| 47= | [Erdős booksize just above the threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/threshold/PROOF.md) | R054 · P7d | — | Pending |
| 49 | [Random hypergraph matching counts](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/PROOF.md) | R047 · P14a | — | Pending |
| 50 | [The permanent of a random bipartite graph is uniform modulo 3](results/algebra-and-coding/wave-10-3-random-bipartite-permanent-mod-3/PROOF.md) | Wave 10.3 | ✅ | [Reviewed](review/reports/wave-10-3.md) |
| 51 | [Balanced repetitions and frame energies](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/frames/PROOF.md) | R045 | — | Pending |
| 52 | [Pach–Tardos cross-intersecting vectors](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/agreements/PROOF.md) | R061 | — | Pending |
| 53= | [Uniform cycle asymptotics over all nontrivial descent sets](results/enumerative-combinatorics/wave-50-8-elizalde-troyka-uniform-cycle-descents/PROOF.md) | Wave 50.8 | ✅ | [Reviewed](review/reports/wave-50-8.md) |
| 53= | [The 213-to-123 rewrite on Young-diagram transversals is confluent](results/enumerative-combinatorics/wave-41-4-stankova-213-123-confluence/PROOF.md) | Wave 41.4 | ✅ | [Reviewed](review/reports/wave-41-4.md) |
| 55= | [Spacing of integrated Brownian persistence exponents](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/order.md) | R063 · P4h | — | Pending |
| 55= | [Fractional Brownian maxima and bridges](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/bridge.md) | R060 · P4g | — | Pending |
| 55= | [Two-sided persistence](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/bilateral.md) | R059 · P4f | — | Pending |
| 58 | [Speyer’s quadratic coefficient in every rank](projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md) | P2a | ✅ | [Reviewed](review/reports/p2a.md) |
| 59 | [Equality and stability in Edwards’ book bound](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/regular/STABILITY.md) | R079 · P7f | — | Pending |
| 60= | [Fixed-choice supermarket queues](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/queues/PROOF.md) | R040 | — | Pending |
| 60= | [Extreme visits on the range boundary](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/boundary/PROOF.md) | R035 | — | Pending |
| 62= | [Booksize jumps at higher Turán thresholds](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/turanjump/PROOF.md) | R057 · P7e | — | Pending |
| 62= | [Boolean cutset thresholds](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cutsets/PROOF.md) | R041 | — | Pending |
| 64 | [Coplanarity thresholds](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/extremal/six.md) | R139 · P13a | — | Pending |
| 65 | [Transcendence of the limiting probability of an unbordered word](results/enumerative-combinatorics/wave-44-5-unbordered-word-limit-transcendence/PROOF.md) | Wave 44.5 | ✅ | [Reviewed](review/reports/wave-44-5.md) |
| 66= | [Hamming weights in arbitrary affine bases](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/bands/mixtures.md) | R038 | — | Pending |
| 66= | [Ford’s complementary divisor problem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ford/complement.md) | R062 · P11c | — | Pending |
| 68= | [Finiteness in rank-dependent optimal stopping](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/secretary/PROOF.md) | R077 | — | Pending |
| 68= | [Quantitative lattice Helly numbers for every $2\le k\le d+1$](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/general.md) | R050 · P9b | — | Pending |
| 70 | [Typical discrepancy of random digital nets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/larcher/uniform.md) | R053 · P15a | — | Pending |
| 71= | [Splitting near an absorbing endpoint](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/splitting.md) | R084 · P4i | — | Pending |
| 71= | [Random perturbations of a planar center](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cycles/cycles.md) | R068 | — | Pending |
| 73= | [Sparse relative expanders](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/affine/affine.md) | R064 | — | Pending |
| 73= | [Typical extension counts of random multidimensional orders](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/typical.md) | R107 · P6f | — | Pending |
| 75 | [Multipartite sandpiles](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/multipartite.md) | R143 · P8e | — | Pending |
| 76 | [Oscillation of random-walk subsequences](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/oscillation.md) | R098 · P5c | — | Pending |
| 77 | [Missing primes of central binomial coefficients](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/nondivisor/PROOF.md) | R046 | — | Pending |
| 78= | [Brownian orthant occupation](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/occupation-profile.md) | R058 · P10e | — | Pending |
| 78= | [The high-density booksize profile](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/densebooks/PROOF.md) | R082 · P7g | — | Pending |
| 80 | [Planar discrete Helly numbers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/plane.md) | R094 · P9d | — | Pending |
| 81 | [The local Ehrhart polynomial of a lattice polytope of large width](results/discrete-geometry-and-tilings/wave-1-1-nill-local-ehrhart-proof/PROOF.md) | Wave 1.1 | ✅ | [Reviewed](review/reports/wave-1-1.md) |
| 82= | [Condorcet winner probability](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newprob/PROOF.md) | R076 | — | Pending |
| 82= | [Sharp degree bounds for linear extensions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/mpi.md) | R081 · P6d | — | Pending |
| 84= | [Proportional cutsets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cutsets/percent.md) | R072 | — | Pending |
| 84= | [Positive Kostka numbers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/partitions/kostka.md) | R086 | — | Pending |
| 86 | [Avoiding the bottom ranks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/laggard/bottom.md) | R083 · P10b | — | Pending |
| 87= | [Poisson zero-cell transition](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/poisson/poisson.md) | R039 · P17a | — | Pending |
| 87= | [Typical Poisson–Voronoi cell](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/poisson/voronoi.md) | R070 · P17b | — | Pending |
| 89= | [Gibbs walks and irrational translates](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newnumber/PROOF.md) | R048 | — | Pending |
| 89= | [Towers of Boolean cubes](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/towers/PROOF.md) | R036 | — | Pending |
| 91= | [Extremal extension counts at sparse edge counts](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/components.md) | R085 · P6e | — | Pending |
| 91= | [Exact minimum booksize on density intervals](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/booksize/PROOF.md) | R097 · P7h | — | Pending |
| 93= | [One-sided consecutive gaps on a circle](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/gaps/PROOF.md) | R113 | — | Pending |
| 93= | [Poisson cell shape fluctuations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/poisson/partial.md) | R071 · P17c | — | Pending |
| 95= | [The permutohedron is the unique optimal Hilbert embedding of its graph metric](results/discrete-geometry-and-tilings/wave-36-5-permutohedron-optimal-euclidean-distortion/PROOF.md) | Wave 36.5 | ✅ | [Reviewed](review/reports/wave-36-5.md) |
| 95= | [Fractional integration conjecture](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/abundo.md) | R102 · P4j | — | Pending |
| 95= | [First-order Mahler numbers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/transcendence/PROOF.md) | R091 | — | Pending |

### T5. Major advances

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 98 | [Optimal star discrepancy with Poisson correlations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/dynamics26/PROOF.md) | R049 | — | Pending |
| 99= | [The odd-cycle Ramsey number with at most two colour changes](results/graphs-and-algorithms/wave-9-6-odd-few-color-cycle-full-proof/PROOF.md) | Wave 9.6 | ✅ | [Reviewed](review/reports/wave-9-6.md) |
| 99= | [Even cycles versus wheels](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cycles/PROOF.md) | R051 | — | Pending |
| 101 | [Factorial speeds of permutation tuples](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/tuples/PROOF.md) | R080 | — | Pending |
| 102 | [Random tanglegram crossing number](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/tangle/PROOF.md) | R067 | — | Pending |
| 103 | [Johnson metric dimension](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/extremal26/PROOF.md) | R093 | — | Pending |
| 104= | [The metric dimension of the Johnson graph on triples: the sharp coefficient 8/13](results/graphs-and-algorithms/wave-32-3-drera-spiga-johnson-triples/PROOF.md) | Wave 32.3 | ✅ | [Reviewed](review/reports/wave-32-3.md) |
| 104= | [The smallest possible first value of a random longest increasing subsequence](results/enumerative-combinatorics/wave-36-4-lis-first-value-limit/PROOF.md) | Wave 36.4 | 🟡 | [Repaired](review/reports/wave-36-4.md) |
| 106 | [Extreme gaps of random walks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walkgaps/PROOF.md) | R116 | — | Pending |
| 107 | [Halton–Kronecker discrepancy](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/hybrid/PROOF.md) | R055 · P15d | — | Pending |
| 108 | [Neighbourly codes](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/topology/PROOF.md) | R105 | — | Pending |
| 109 | [The interval Schur conjecture fails at four colors](results/number-theory-and-additive/wave-51-7-aragao-chapman-ortega-souza-interval-schur/PROOF.md) | Wave 51.7 | ✅ | [Reviewed](review/reports/wave-51-7.md) |
| 110 | [Recovering full information from walk ranks](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/rankwalk/PROOF.md) | R089 | — | Pending |
| 111= | [Clique-intersecting hypergraphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/horizon/PROOF.md) | R075 | — | Pending |
| 111= | [Typical discrepancy of polynomial lattices](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/larcher/digital.md) | R096 · P15b | — | Pending |
| 113 | [Every sumset-intersection spectrum containing 1 occurs in the integers](results/number-theory-and-additive/wave-55-6-arbitrary-sumset-intersection-spectra-in-z/PROOF.md) | Wave 55.6 | ✅ | [Reviewed](review/reports/wave-55-6.md) |
| 114 | [High-dimensional grid orders](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/grids/PROOF.md) | R099 · P6i | — | Pending |
| 115 | [Affine expansion on a prime field](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/affine/PROOF.md) | R087 | — | Pending |
| 116 | [The Novik–Zheng Λ spheres are nonpolytopal beyond the initial cross-polytope](results/posets-and-topology/wave-14-4-lambda-sphere-nonpolytopality/PROOF.md) | Wave 14.4 | ✅ | [Reviewed](review/reports/wave-14-4.md) |
| 117 | [Hypercube rook packings](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/rooks/PROOF.md) | R125 | — | Pending |
| 118 | [Small-Hurst survival rates](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/rough.md) | R108 · P4k | — | Pending |
| 119 | [Sequential union-entropy barrier](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/union/PROOF.md) | R074 | — | Pending |
| 120 | [Even cycles with leaves](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/graphs/PROOF.md) | R104 | — | Pending |
| 121= | [Equality of binary linear-code weight enumerators is C_=P-complete](results/algebra-and-coding/wave-41-8-binary-weight-enumerator-equality/PROOF.md) | Wave 41.8 | 🟡 | [Reviewed](review/reports/wave-41-8.md) |
| 121= | [A negative answer to Elizalde–Noy Question 7.2](results/enumerative-combinatorics/wave-5-6-consecutive-avoidance-not-entire/PROOF.md) | Wave 5.6 | ✅ | [Reviewed](review/reports/wave-5-6.md) |
| 121= | [Exact minimum degree-6 monomial cover for all n (Merino et al. Conj. 5.6)](results/discrete-geometry-and-tilings/audit-2-3-sextic-minimum-monomial-covers/PROOF.md) | Audit 2.3 | ✅ | [Reviewed](review/reports/audit-2-3.md) |
| 124 | [Weighted constant cross intersections](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/acz/weighted.md) | R136 | — | Pending |
| 125 | [Prime supports near full density](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/support/near-full.md) | R147 · P16b | — | Pending |
| 126 | [Cayley tree packings](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/asymptotic/cayley/PROOF.md) | R101 | — | Pending |
| 127 | [Speyer’s nominal penultimate coefficient in every rank](projects/speyer-g-polynomial-and-panzer-n2/proofs/penultimate.md) | P2b | ✅ | [Reviewed](review/reports/p2b.md) |
| 128 | [Diagonal wheel Ramsey bound](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/wheels/PROOF.md) | R095 | — | Pending |
| 129= | [Chip-firing maximum periods](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/fresh/PROOF.md) | R119 | — | Pending |
| 129= | [Definite curvature](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geometry-next/definite-all-dimensions.md) | R110 · P13c | — | Pending |
| 131 | [Combinatorial batch codes with fixed item excess](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/batch/PROOF.md) | R100 | — | Pending |
| 132= | [Exact iff onset for monic p-adic polynomial root-count stabilization (MO 515610 Q2)](results/algebra-and-coding/audit-a3-monic-padic-root-stabilization/PROOF.md) | Audit A3 | ✅ | [Reviewed](review/reports/audit-a3.md) |
| 132= | [The zero-radius forest theorem and an exact singleton law](results/analysis-probability-and-optimization/wave-51-2-berzunza-ojeda-janson-zero-radius-forests/PROOF.md) | Wave 51.2 | ✅ | [Reviewed](review/reports/wave-51-2.md) |
| 134 | [Sumset races](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/additive/quadratic/subquadratic.md) | R120 | — | Pending |
| 135 | [Eulerian orientations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/asymptotic/Eulerian-orientations.md) | R121 | — | Pending |
| 136 | [Folded-cube measurements](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/folded-cubes/PROOF.md) | R130 | — | Pending |
| 137 | [Nonrepetitive chromatic roots](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/thue/DENSITY.md) | R066 | — | Pending |
| 138 | [Three triangle densities at the Edwards book threshold](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/books/PROOF.md) | R133 · P7i | — | Pending |
| 139= | [A diameter bound for multicolored Sperner simplices](results/posets-and-topology/wave-4-5-sperner-multicolor-proof/PROOF.md) | Wave 4.5 | ✅ | [Reviewed](review/reports/wave-4-5.md) |
| 139= | [No constant number of disjoint convex curves suffices for planar drawings](results/discrete-geometry-and-tilings/wave-15-7-disjoint-convex-curve-support/PROOF.md) | Wave 15.7 | ⚙️ | [Reviewed](review/reports/wave-15-7.md) |
| 139= | [A modular obstruction, a torus counterexample, and the high-dimensional density limit](results/discrete-geometry-and-tilings/wave-20-8-monochromatic-grid-density-conjectures/PROOF.md) | Wave 20.8 | 🟡 | [Reviewed](review/reports/wave-20-8.md) |
| 142 | [Small balls in vertex-transitive graphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/balls/PROOF.md) | R103 | — | Pending |
| 143 | [Triangle-free multiple covers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/multicover/PROOF.md) | R073 | — | Pending |
| 144= | [Minimal strong digraphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/digraph/digraph.md) | R088 | — | Pending |
| 144= | [Extremal tanglegrams](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/tangle/arbitrary.md) | R069 | — | Pending |
| 146 | [Random interval orders](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/interval.md) | R135 · P6g | — | Pending |
| 147 | [Cyclic pattern avoidance](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/enumeration/PROOF.md) | R117 | — | Pending |
| 148 | [Majority persistence](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/majority.md) | R137 · P10f | — | Pending |
| 149= | [Simultaneous all-index sharp Ehrhart lower bound for large dimensions (Tsuchiya Conj. 2.6)](partials/audit-b10-tsuchiya-ehrhart-simultaneous-asymptotic/PROOF.md) | Audit B10 | ⚙️ | [Reviewed](review/reports/audit-b10.md) |
| 149= | [Strict unimodality of labelled triangle-free graph counts for sufficiently large n (MO 435881)](partials/audit-a6-triangle-free-eventual-unimodality/PROOF.md) | Audit A6 | ⚙️ | [Repaired](review/reports/audit-a6.md) |
| 149= | [The five-point quantitative lattice Helly number in every dimension](partials/wave-2-6-helly-five-all-dimensions/PROOF.md) | Wave 2.6 | ✅ | [Reviewed](review/reports/wave-2-6.md) |
| 149= | [Zero-total forms: existence criterion and sharp divisor](projects/sarkozy-sos-problem-7-1/01-ordered-total-zero.md) | P3b | ⚙️ | [Reviewed](review/reports/p3b.md) |
| 153 | [Tamari rowmotion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/dynamics/PROOF.md) | R118 | — | Pending |
| 154 | [Online carpooling](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/external/carpooling.md) | R123 | — | Pending |
| 155 | [The exact C₄-free extremal number on 70 vertices is 301](results/graphs-and-algorithms/wave-39-8-c4-free-extremal-70-vertices/PROOF.md) | Wave 39.8 | ✅ | [Reviewed](review/reports/wave-39-8.md) |
| 156 | [Ordinary graph perfect matchings modulo eight](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/HAFNIAN.md) | R126 · P14b | — | Pending |
| 157= | [Cooper’s one-window question](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/grids/single.md) | R114 · P6j | — | Pending |
| 157= | [Fishburn’s prescribed antichain](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/antichain.md) | R138 · P6h | — | Pending |
| 159= | [Exact invariant triangulation denominator for two regular simplexes](results/discrete-geometry-and-tilings/wave-19-1-product-simplex-exact-triangulation-denominator/PROOF.md) | Wave 19.1 | ✅ | [Reviewed](review/reports/wave-19-1.md) |
| 159= | [Every exposed red cherry is optimal](results/graphs-and-algorithms/wave-54-6-convex-grabbing-greedy/PROOF.md) | Wave 54.6 | ✅ | [Reviewed](review/reports/wave-54-6.md) |
| 161 | [Panzer’s two identities](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/matroid/panzer-47.md) | R155 · P2m | — | Pending |
| 162= | [The exact monochromatic four-cycle packing minimum at even projective-plane orders](partials/wave-7-1-monochromatic-c4-exact-even-plane-orders/PROOF.md) | Wave 7.1 | ⚙️ | [Reviewed](review/reports/wave-7-1.md) |
| 162= | [Exact quadratic Steiner sparsifiers at bounded treewidth](partials/wave-5-7-steiner-sparsifiers-bounded-treewidth/PROOF.md) | Wave 5.7 | ✅ | [Reviewed](review/reports/wave-5-7.md) |
| 164 | [Gaps for binary quadratic forms](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/forms/PROOF.md) | R134 | — | Pending |
| 165 | [Exact law for the number of patterns in a random permutation](results/enumerative-combinatorics/wave-24-3-random-permutation-pattern-law/PROOF.md) | Wave 24.3 | ⚙️ | [Reviewed](review/reports/wave-24-3.md) |
| 166= | [Layered set partition avoidance](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/layered/PROOF.md) | R090 | — | Pending |
| 166= | [Distinct palindromes and squares](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/palindrome/PROOF.md) | R109 | — | Pending |
| 168= | [The PSD zero forcing number of a Steiner triple system incidence graph](results/graphs-and-algorithms/wave-32-6-deaett-hall-steiner-psd-zero-forcing/PROOF.md) | Wave 32.6 | ✅ | [Reviewed](review/reports/wave-32-6.md) |
| 168= | [Composite group counts in three dimensions](projects/colorful-convex-partitions/README.md#theorem-register) | P1b | 🖥️ | [Reviewed](review/reports/p1b.md) |
| 168= | [Signed lists of lengths two through four](projects/sarkozy-sos-problem-7-1/mixed-sign-arity-four.md) | P3c | ⚙️ | [Reviewed](review/reports/p3c.md) |

### T6. Strong general results

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 171= | [Every K2,3-free graph with a medico vertex is a partial cube](results/graphs-and-algorithms/wave-27-8-k-median-partial-cube-embedding/PROOF.md) | Wave 27.8 | ✅ | [Reviewed](review/reports/wave-27-8.md) |
| 171= | [The complete triplet classification for random ordered hypermatchings](results/graphs-and-algorithms/wave-51-6-dudek-grytczuk-przybylo-rucinski-nonharmonious-triples/PROOF.md) | Wave 51.6 | ⬜ | [Reviewed](review/reports/wave-51-6.md) |
| 173 | [Discrepancy of nested perfect necklaces](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/necklaces/PROOF.md) | R115 · P15f | — | Pending |
| 174 | [Ewens invariant sets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/permutations/PROOF.md) | R131 | — | Pending |
| 175 | [Symmetric rendezvous at the deadline](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/stoch26/PROOF.md) | R122 | — | Pending |
| 176 | [Negative coefficients for all m > 4 in Andrews–El Bachraoui Open Problem 1](results/number-theory-and-additive/audit-1-1-andrews-el-bachraoui-open-problem-1/PROOF.md) | Audit 1.1 | 🟢 | [Reviewed](review/reports/audit-1-1.md) |
| 177 | [Separated translates](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/horizon/separated.md) | R111 | — | Pending |
| 178 | [Weighted adjacency spread](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/spectral26/PROOF.md) | R112 | — | Pending |
| 179= | [Sharp minimum clumsy-packing density over connected mixed palettes at fixed area](results/discrete-geometry-and-tilings/audit-a4-connected-clumsy-palette-density/PROOF.md) | Audit A4 | ✅ | [Reviewed](review/reports/audit-a4.md) |
| 179= | [The Manin matrix variety is neither irreducible, normal, nor Cohen–Macaulay](results/algebra-and-coding/wave-36-1-manin-variety-two-components/PROOF.md) | Wave 36.1 | ⚙️ | [Reviewed](review/reports/wave-36-1.md) |
| 181 | [Border probabilities](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/words/PROOF.md) | R149 | — | Pending |
| 182 | [Metric quadratic discrepancy](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/quadratics/PROOF.md) | R141 | — | Pending |
| 183= | [Escape from singularity in the incremental random-matrix walk](results/analysis-probability-and-optimization/wave-42-2-random-matrix-walk-singularity/PROOF.md) | Wave 42.2 | ⚙️ | [Reviewed](review/reports/wave-42-2.md) |
| 183= | [A counterexample family to the normalized curvature–diameter conjecture](results/graphs-and-algorithms/wave-2-5-curvature-counterexample-hypercube-blowups/PROOF.md) | Wave 2.5 | ✅ | [Reviewed](review/reports/wave-2-5.md) |
| 183= | [Refutation of unweighted determinant-minor Sperner property (MO 288872 Q2)](results/posets-and-topology/audit-d7-determinant-sperner-mo288872/PROOF.md) | Audit D7 | ✅ | [Reviewed](review/reports/audit-d7.md) |
| 186 | [Terminal discrepancy](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/external/terminal.md) | R124 | — | Pending |
| 187= | [A sphere whose canonical 2-stacked filling is not a topological ball](results/posets-and-topology/wave-3-8-stacked-filling-double-suspension-counterexample/PROOF.md) | Wave 3.8 | ⬜ | [Reviewed](review/reports/wave-3-8.md) |
| 187= | [Exact positions of the unique Erdős–Szekeres subsequence](results/enumerative-combinatorics/wave-45-3-unique-erdos-szekeres-positions/PROOF.md) | Wave 45.3 | ✅ | [Reviewed](review/reports/wave-45-3.md) |
| 187= | [The binomial-basis coefficients of nested binomials are log-concave](results/enumerative-combinatorics/wave-59-2-nested-binomial-log-concavity/PROOF.md) | Wave 59.2 | ✅ | [Reviewed](review/reports/wave-59-2.md) |
| 190 | [One repeated modulus](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/numbers/quadratic.md) | R142 | — | Pending |
| 191= | [The unrestricted inducibility of Q4 is 1/2](results/graphs-and-algorithms/wave-4-3-q4-unrestricted-inducibility/PROOF.md) | Wave 4.3 | ✅ | [Reviewed](review/reports/wave-4-3.md) |
| 191= | [The escaping local limits of every Fermat spiral](results/discrete-geometry-and-tilings/wave-14-2-fermat-spiral-chabauty-limits/PROOF.md) | Wave 14.2 | ⚙️ | [Reviewed](review/reports/wave-14-2.md) |
| 191= | [Simple adjacency spectrum of Feigenbaum graphs at all levels n >= 2](results/graphs-and-algorithms/audit-2-5-feigenbaum-simple-spectrum/PROOF.md) | Audit 2.5 | ✅ | [Reviewed](review/reports/audit-2-5.md) |
| 194 | [Divergence rates for secretary losses](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/secretary/growth.md) | R145 | — | Pending |
| 195 | [Inhomogeneous Poisson correlations](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/dynamics26/INHOMOGENEOUS.md) | R144 | — | Pending |
| 196= | [Arithmetic-free quartic threshold for Wilf (draft)](partials/wave-1-5-wilf-quartic-bound-draft/PROOF.md) | Wave 1.5 | ⬜ | [Reviewed](review/reports/wave-1-5.md) |
| 196= | [Clustered-majority theorem](projects/colorful-convex-partitions/01-clustered-majority.md) | P1d | ⚙️ | [Reviewed](review/reports/p1d.md) |
| 198 | [The descent polynomial for (n−4)-stack-sortable permutations is real-rooted](results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/PROOF.md) | Wave 56.7 | ✅ | [Reviewed](review/reports/wave-56-7.md) |
| 199 | [Directional Hermite matrices](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/analytic/directions.md) | R129 | — | Pending |
| 200 | [Two asymptotic regimes for Stanley’s alternating-block subsequences](results/analysis-probability-and-optimization/wave-60-7-mo210098-stanley-crossover/PROOF.md) | Wave 60.7 | ⚙️ | [Reviewed](review/reports/wave-60-7.md) |
| 201 | [Hammersley–lattice discrepancy](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/hybrid/PROOF.md#5-a-finite-corollary) | R146 · P15e | — | Pending |
| 202= | [No uniform single-direction recurrence for the LIS array](results/enumerative-combinatorics/wave-53-7-lis-bivariate-nonholonomic/PROOF.md) | Wave 53.7 | ⬜ | [Reviewed](review/reports/wave-53-7.md) |
| 202= | [Sharp constant 81215/144144 for distinct closed-neighborhood maxima (MO 150906 follow-up)](self-posed/audit-c3-closed-neighborhood-maxima-sharp-constant/PROOF.md) | Audit C3 | ✅ | [Reviewed](review/reports/audit-c3.md) |
| 204 | [Seaweed log-concavity](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/enumeration/MIDDLE.md) | R148 | — | Pending |
| 205 | [Typical hypergraph targets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/horizon/patterns.md) | R128 | — | Pending |
| 206= | [The sharp worst-case norm of a compressed random permutation](results/analysis-probability-and-optimization/wave-42-6-random-permutation-compression/PROOF.md) | Wave 42.6 | ✅ | [Reviewed](review/reports/wave-42-6.md) |
| 206= | [A uniform additive constant in online component stopping on trees](results/graphs-and-algorithms/wave-32-7-lason-online-tree-components-constant/PROOF.md) | Wave 32.7 | ⬜ | [Reviewed](review/reports/wave-32-7.md) |
| 206= | [Log-free Omega(H^(3/2)) lower and O(H^2) upper bounds on sumset-race diameter](partials/audit-b8-sumset-race-diameter-bounds/PROOF.md) | Audit B8 | ⬜ | [Reviewed](review/reports/audit-b8.md) |
| 206= | [Low-rank Speyer positivity through five; cubic through six](projects/speyer-g-polynomial-and-panzer-n2/proofs/low-rank.md) | P2c | ✅ | [Reviewed](review/reports/p2c.md) |
| 210= | [The Feigenbaum empirical spectral distribution has a continuous limit](results/graphs-and-algorithms/wave-11-f-feigenbaum-spectral-limit/PROOF.md) | Wave 11.F | ✅ | [Reviewed](review/reports/wave-11-f.md) |
| 210= | [The leading logarithm of the number of minimally strong digraphs](partials/wave-46-8-minimally-strong-digraph-log-asymptotics/PROOF.md) | Wave 46.8 | ⚙️ | [Reviewed](review/reports/wave-46-8.md) |
| 210= | [First-cut obstructions for colorful convex partitions](projects/colorful-convex-partitions/06-three-group-obstruction-and-dimension-lift.md) | P1c | 🖥️ | [Reviewed](review/reports/p1c.md) |
| 213 | [First interval above one in symmetric rendezvous](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/stoch26/after-one.md) | R132 | — | Pending |
| 214 | [Covering subspaces meeting a fixed flat](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/qcover/PROOF.md) | R154 | — | Pending |
| 215 | [Exact planar specialty for every exceptional edge count](results/graphs-and-algorithms/wave-45-5-planar-specialty-question-24/PROOF.md) | Wave 45.5 | 🟢 | [Reviewed](review/reports/wave-45-5.md) |
| 216 | [Avoiding abstract squares with planar constraint graphs](results/enumerative-combinatorics/wave-51-3-grytczuk-pawlik-pleszczynski-planar-abstract-squares/PROOF.md) | Wave 51.3 | ⚙️ | [Reviewed](review/reports/wave-51-3.md) |
| 217 | [Carousel tournaments](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newstructure/PROOF.md) | R127 | — | Pending |
| 218 | [Six-point lattice Helly numbers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/PROOF.md) | R156 · P9c | — | Pending |
| 219= | [A classification and character formula for the anchored factorizations](results/algebra-and-coding/wave-60-6-mo228710-anchored-factorizations/PROOF.md) | Wave 60.6 | 🟡 | [Reviewed](review/reports/wave-60-6.md) |
| 219= | [Minimum spanning-tree leaf covers via separator coloring](results/graphs-and-algorithms/wave-45-8-spanning-tree-leaf-cover/PROOF.md) | Wave 45.8 | ⚙️ | [Reviewed](review/reports/wave-45-8.md) |
| 219= | [A criterion for all triples of prefix reversals](results/enumerative-combinatorics/wave-16-2-pancake-prefix-reversal-full-test/PROOF.md) | Wave 16.2 | 🟡 | [Reviewed](review/reports/wave-16-2.md) |
| 219= | [Exact-size translate packings: one third is the sharp universal constant for solvable groups](self-posed/wave-42-1-prescribed-size-solvable-group-tiling/PROOF.md) | Wave 42.1 | ✅ | [Reviewed](review/reports/wave-42-1.md) |
| 223 | [Binary permanent modulo eight](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/mod-eight.md) | R157 · P14c | — | Pending |
| 224= | [Mixed-sign existence criteria in arbitrary arity](projects/sarkozy-sos-problem-7-1/05-signed-families.md) | P3d | ⚙️ | [Reviewed](review/reports/p3d.md) |
| 224= | [Panzer’s second invariant for three graph families](projects/speyer-g-polynomial-and-panzer-n2/proofs/panzer-n2.md) | P2d | 🖥️ | [Reviewed](review/reports/p2d.md) |
| 224= | [Clone-block, terminal-block and ordinary-flat identities](projects/speyer-g-polynomial-and-panzer-n2/proofs/clone-recursion.md) | P2e | ⚙️ | [Reviewed](review/reports/p2e.md) |
| 227 | [Spectral Moore transition](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/eigen26/PROOF.md) | R151 | — | Pending |
| 228 | [Rendezvous strategy compression](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/stoch26/compression.md) | R158 | — | Pending |
| 229 | [Fewest bases of coloopless paving matroids: the two-outside-point construction](self-posed/wave-49-1-coloopless-paving-extremal-bases/PROOF.md) | Wave 49.1 | ✅ | [Reviewed](review/reports/wave-49-1.md) |
| 230 | [Prime-power colorful partitions](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/colorful-next/digit-packets.md) | R165 · P1g | — | Pending |
| 231 | [Clique coloring one-bend grid paths](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/cliquegrid/PROOF.md) | R161 | — | Pending |
| 232= | [Chu proof packet: precise combined scope](results/number-theory-and-additive/wave-2-1-chu-scope-audit/PROOF.md) | Wave 2.1 | ⬜ | [Reviewed](review/reports/wave-2-1.md) |
| 232= | [A uniform O(d log d) genus bound for deformed monotone Hurwitz interlacing](partials/wave-16-6-monotone-hurwitz-uniform-genus/PROOF.md) | Wave 16.6 | ⚙️ | [Reviewed](review/reports/wave-16-6.md) |
| 234 | [A nearly complete invertible bipartite graph whose permanent resists one edit](results/algebra-and-coding/wave-10-4-dense-permanent-one-edit-counterexample/PROOF.md) | Wave 10.4 | ✅ | [Reviewed](review/reports/wave-10-4.md) |

### T7. Strong scoped advances

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 235 | [A regular irreducible CIS graph need not be vertex-transitive](results/graphs-and-algorithms/wave-33-2-dobson-regular-cis-counterexample/PROOF.md) | Wave 33.2 | 🟡 | [Reviewed](review/reports/wave-33-2.md) |
| 236 | [Small basic periods](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/periods/hierarchy.md) | R152 | — | Pending |
| 237= | [The alternating-permutation embedding constant and its logarithmic correction](results/analysis-probability-and-optimization/wave-31-8-online-embedding-alternating-asymptotic/PROOF.md) | Wave 31.8 | ⚙️ | [Reviewed](review/reports/wave-31-8.md) |
| 237= | [Counting word-trees for arbitrary words](results/enumerative-combinatorics/wave-53-1-chapuy-word-trees/PROOF.md) | Wave 53.1 | ✅ | [Reviewed](review/reports/wave-53-1.md) |
| 239 | [Equilateral sets near two and four](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newgeo/PROOF.md) | R170 | — | Pending |
| 240 | [A finite commutative medial magma with no large row matching](results/algebra-and-coding/wave-38-1-medial-magma-matching-counterexample/PROOF.md) | Wave 38.1 | 🟡 | [Reviewed](review/reports/wave-38-1.md) |
| 241= | [Many periods on one graph](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/fresh/timer.md) | R150 | — | Pending |
| 241= | [Chip-firing stabilization](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/fresh/stability.md) | R159 | — | Pending |
| 243= | [A single extra colour can increase recolouring diameter by a linear factor](results/graphs-and-algorithms/wave-33-7-cambie-unbounded-recolouring-jump/PROOF.md) | Wave 33.7 | ⬜ | [Reviewed](review/reports/wave-33-7.md) |
| 243= | [Almost every binary shuffle square has many roots](results/enumerative-combinatorics/wave-51-4-datko-pawlik-roots-of-binary-shuffle-squares/PROOF.md) | Wave 51.4 | ⬜ | [Reviewed](review/reports/wave-51-4.md) |
| 245= | [Finite Heisenberg growth polynomials in every dimension](results/algebra-and-coding/wave-36-6-finite-heisenberg-spherical-growth/PROOF.md) | Wave 36.6 | ⚙️ | [Reviewed](review/reports/wave-36-6.md) |
| 245= | [The exact sign of the rectangle-partition Wronskian](results/enumerative-combinatorics/wave-44-1-partition-wronskian-exact-sign/PROOF.md) | Wave 44.1 | 🟡 | [Reviewed](review/reports/wave-44-1.md) |
| 245= | [Exact enumeration for arbitrary simultaneous Dyck subsequence avoidance](results/enumerative-combinatorics/wave-55-8-multiple-dyck-subsequence-avoidance/PROOF.md) | Wave 55.8 | ⚙️ | [Reviewed](review/reports/wave-55-8.md) |
| 245= | [A uniform algebraic generating function at every finite pop-stack depth](partials/wave-13-4-all-finite-depth-pop-stack-gf/PROOF.md) | Wave 13.4 | ✅ | [Reviewed](review/reports/wave-13-4.md) |
| 249 | [Star discrepancy constant](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/star/PROOF.md) | R164 | — | Pending |
| 250 | [Monotone path lengths on any product of simplices are log-concave](results/discrete-geometry-and-tilings/wave-55-1-product-simplex-log-concavity/PROOF.md) | Wave 55.1 | ⬜ | [Reviewed](review/reports/wave-55-1.md) |
| 251= | [Inverse theorem for restricted products in biordered groups](self-posed/wave-45-6-biordered-restricted-products/PROOF.md) | Wave 45.6 | ⚙️ | [Reviewed](review/reports/wave-45-6.md) |
| 251= | [An exponential saving for half-length cycles in cubic graphs](results/graphs-and-algorithms/wave-44-8-cubic-half-cycle-exponential-saving/PROOF.md) | Wave 44.8 | ⚙️ | [Reviewed](review/reports/wave-44-8.md) |
| 253 | [Binary extension complexity](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/polyhedral/PROOF.md) | R140 | — | Pending |
| 254 | [Polynomial-time exact probability of graphical IID degree tuples](self-posed/wave-43-8-weighted-graphical-degree-count/PROOF.md) | Wave 43.8 | ⚙️ | [Reviewed](review/reports/wave-43-8.md) |
| 255 | [Growing moduli](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/sparse.md) | R172 · P14e | — | Pending |
| 256 | [Sparse matching residues](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/sparser.md) | R162 · P14d | — | Pending |
| 257= | [The exact finite-grid Jensen stability constants](results/analysis-probability-and-optimization/wave-60-1-exact-jensen-stability-on-finite-grids/PROOF.md) | Wave 60.1 | 🟡 | [Reviewed](review/reports/wave-60-1.md) |
| 257= | [Palindromicity classification and root counterexamples for nested binomials](results/enumerative-combinatorics/wave-57-5-nested-binomial-polynomial-conjectures/PROOF.md) | Wave 57.5 | 🟡 | [Reviewed](review/reports/wave-57-5.md) |
| 259 | [The asymptotic clause of Caro–Lauri–Zarb Problem 7](results/graphs-and-algorithms/wave-9-2-degree-monotone-asymptotic-proof/PROOF.md) | Wave 9.2 | ⬜ | [Reviewed](review/reports/wave-9-2.md) |
| 260 | [Nested semi-perfect necklaces](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/necklaces/semi.md) | R153 · P15g | — | Pending |
| 261 | [Two-width Ferrers boards have dominant colorings, and all their color profiles are characterized](partials/wave-41-2-two-width-ferrers-all-color-profiles/PROOF.md) | Wave 41.2 | ⚙️ | [Reviewed](review/reports/wave-41-2.md) |
| 262 | [Alzer–Berg boundary](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/newanalysis/PROOF.md) | R166 | — | Pending |
| 263 | [Exact chromatic number of every circulant containing an arithmetic pair of jumps](self-posed/wave-40-3-circulants-arithmetic-pair-chromatic/PROOF.md) | Wave 40.3 | 🖥️ | [Reviewed](review/reports/wave-40-3.md) |
| 264 | [Conditional invariant-set counts](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/permutations/multiplicity.md) | R160 | — | Pending |
| 265 | [The proposed 2n−4 distance-query optimum fails at six vertices](results/graphs-and-algorithms/wave-59-7-tree-diameter-distance-query-optimality-counterexample/PROOF.md) | Wave 59.7 | 🟢 | [Reviewed](review/reports/wave-59-7.md) |
| 266 | [Rank-two index coding over every fixed finite field](results/algebra-and-coding/wave-3-1-minrank-two-projective-line/PROOF.md) | Wave 3.1 | 🟡 | [Reviewed](review/reports/wave-3-1.md) |

### T8. Strong specialized results

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 267 | [High-rate Reed–Muller codes: the no-consecutive-ones count in every coset](partials/wave-46-2-reed-muller-runlength-high-rate/PROOF.md) | Wave 46.2 | ⬜ | [Reviewed](review/reports/wave-46-2.md) |
| 268 | [Mean collision probability of permutation orders](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/orders/PROOF.md) | R163 | — | Pending |
| 269= | [An involution-principle bijection for strong digraphs and cycles of tournaments](bijections-and-methods/wave-10-2-gessel-strong-digraph-cycle-bijection/PROOF.md) | Wave 10.2 | ⚙️ | [Reviewed](review/reports/wave-10-2.md) |
| 269= | [A growing number of missing sums under a matching deletion](results/number-theory-and-additive/wave-1-2-ouyang-logarithmic-missing-sums/PROOF.md) | Wave 1.2 | ⬜ | [Reviewed](review/reports/wave-1-2.md) |
| 269= | [Every real number is an attainable limiting derangement proportion](results/enumerative-combinatorics/wave-15-3-derangement-proportion-interval/PROOF.md) | Wave 15.3 | ⚙️ | [Reviewed](review/reports/wave-15-3.md) |
| 272 | [Disjoint positional additive factors of the integers](results/number-theory-and-additive/wave-36-8-disjoint-positional-additive-factors/PROOF.md) | Wave 36.8 | ⚙️ | [Reviewed](review/reports/wave-36-8.md) |
| 273 | [Computing Mahler exponents](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/transcendence/EFFECTIVE.md) | R173 | — | Pending |
| 274 | [Two-direction rook covers](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/rooks/flags.md) | R171 | — | Pending |
| 275= | [Mellit's ULU = NU: an elementary Bruhat-cell count](bijections-and-methods/wave-34-2-mellit-ulu-nu/PROOF.md) | Wave 34.2 | ⬜ | [Reviewed](review/reports/wave-34-2.md) |
| 275= | [The exact spectrum of smooth unit-edge lattice polygons](results/discrete-geometry-and-tilings/wave-47-3-smooth-unit-edge-polygon-spectrum/PROOF.md) | Wave 47.3 | 🖥️ | [Reviewed](review/reports/wave-47-3.md) |
| 275= | [Eventual unimodality for iterated pyramids](results/discrete-geometry-and-tilings/wave-55-2-iterated-pyramid-eventual-unimodality/PROOF.md) | Wave 55.2 | ⬜ | [Reviewed](review/reports/wave-55-2.md) |
| 275= | [Logarithmically many shattered parts can be necessary](results/posets-and-topology/wave-46-3-shattered-partition-log-lower-bound/PROOF.md) | Wave 46.3 | ⬜ | [Reviewed](review/reports/wave-46-3.md) |
| 275= | [The exact worst boundary-box ratio for order polytopes](results/posets-and-topology/wave-47-2-order-polytope-boundary-box-ratio/PROOF.md) | Wave 47.2 | ⬜ | [Reviewed](review/reports/wave-47-2.md) |
| 280 | [Unequal leaf counts](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/graphs/off_diagonal.md) | R167 | — | Pending |
| 281 | [Dimension-four obstruction](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/extremal/dimension-four.md) | R176 · P13b | — | Pending |
| 282 | [A simplex–matrix bijection for the classical parking-function polytope](bijections-and-methods/wave-7-4-parking-function-simplex-matrix-bijection/PROOF.md) | Wave 7.4 | ⬜ | [Reviewed](review/reports/wave-7-4.md) |
| 283 | [A joint signed Poisson approximation for fixed points and forbidden adjacencies](self-posed/wave-41-1-bounded-degree-adjacency-joint-law/PROOF.md) | Wave 41.1 | ⬜ | [Reviewed](review/reports/wave-41-1.md) |
| 284 | [Laudone’s inequality](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/enumeration/LAUDONE.md) | R177 | — | Pending |
| 285 | [Regular polygons in centered polygonal grids](results/discrete-geometry-and-tilings/wave-52-6-centered-n-gon-regular-subpolygons/PROOF.md) | Wave 52.6 | ⬜ | [Reviewed](review/reports/wave-52-6.md) |
| 286 | [Representative map spanning trees are NP-hard, even with triangular marked regions](results/graphs-and-algorithms/wave-15-6-representative-map-spanning-trees/PROOF.md) | Wave 15.6 | ⬜ | [Reviewed](review/reports/wave-15-6.md) |
| 287 | [Positive alternating prefixes are strongly NP-complete](results/graphs-and-algorithms/wave-43-2-positive-alternating-prefixes/PROOF.md) | Wave 43.2 | ⚙️ | [Reviewed](review/reports/wave-43-2.md) |
| 288 | [Irreducible coverings](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/numbers/triples.md) | R169 | — | Pending |
| 289 | [Generating totally balanced hypergraphs by reverse nest elimination](bijections-and-methods/wave-55-5-generating-totally-balanced-hypergraphs/PROOF.md) | Wave 55.5 | ⚙️ | [Reviewed](review/reports/wave-55-5.md) |
| 290 | [Weighted Ehrhart series](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/polyhedral/fibers.md) | R174 | — | Pending |
| 291 | [Convex subgraphs inherit a medico vertex](results/graphs-and-algorithms/wave-22-7-convex-subgraphs-of-kmedian-graphs/PROOF.md) | Wave 22.7 | ✅ | [Reviewed](review/reports/wave-22-7.md) |
| 292= | [Exact tree (t,r)-broadcast domination beyond path decompositions](results/graphs-and-algorithms/wave-33-3-tree-broadcast-domination-profiles/PROOF.md) | Wave 33.3 | ⚙️ | [Reviewed](review/reports/wave-33-3.md) |
| 292= | [Stock conditions, supercell rounding and bridge criteria](projects/colorful-convex-partitions/21-remainder-closure.md) | P1e | ⚙️ | [Reviewed](review/reports/p1e.md) |
| 292= | [Positivity for structured short-circuit and cocircuit families](projects/speyer-g-polynomial-and-panzer-n2/structured-short-circuit/README.md) | P2f | ⚙️ | [Revised scope](review/reports/p2f.md) |
| 295 | [Groups of close translates](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/horizon/close.md) | R168 | — | Pending |
| 296 | [A connected (even bounded) poset with more negative Cartan eigenvalues](results/posets-and-topology/wave-37-1-cartan-inertia-negative-majority/PROOF.md) | Wave 37.1 | 🖥️ | [Reviewed](review/reports/wave-37-1.md) |
| 297 | [Quartic benchmark: bound 88 and structural exclusion](projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-loopless-88-and-eight-cycles.md) | P3e | ⚙️ | [Reviewed](review/reports/p3e.md) |

### T9. Substantial contributions

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 298= | [Xu–Yan Problem 5.8 has a negative answer](results/algebra-and-coding/wave-50-3-xu-yan-t-eight-squares/PROOF.md) | Wave 50.3 | 🟢 | [Reviewed](review/reports/wave-50-3.md) |
| 298= | [The robust line-graph inequality fails, minimally at five vertices](results/graphs-and-algorithms/wave-51-5-bacso-patkos-tuza-vizer-robust-line-graph/PROOF.md) | Wave 51.5 | 🟡 | [Reviewed](review/reports/wave-51-5.md) |
| 300= | [Gaussian convex-hull intersection probabilities in dimensions two and three](partials/wave-59-6-planar-gaussian-radon-concavity/PROOF.md) | Wave 59.6 | 🖥️ | [Reviewed](review/reports/wave-59-6.md) |
| 300= | [Sublinear doubly resolving sets for folded hypercubes](partials/wave-16-8-folded-cube-doubly-resolving/PROOF.md) | Wave 16.8 | ⚙️ | [Reviewed](review/reports/wave-16-8.md) |
| 302 | [Local folded-cube parameter](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/folded-cubes/local.md) | R175 | — | Pending |
| 303= | [The sharp exponential rate of the two-path Manhattan determinant](partials/wave-43-6-manhattan-determinant-entropy/PROOF.md) | Wave 43.6 | ⚙️ | [Reviewed](review/reports/wave-43-6.md) |
| 303= | [The exact shortest length of a 4-permutation-avoiding word](results/enumerative-combinatorics/wave-42-5-four-permutation-avoiding-words/PROOF.md) | Wave 42.5 | ⚙️ | [Reviewed](review/reports/wave-42-5.md) |
| 303= | [A sublinear coloring with no two-by-two subgrid having both diagonals constant](partials/wave-46-5-grid-no-equal-diagonals/PROOF.md) | Wave 46.5 | ⬜ | [Reviewed](review/reports/wave-46-5.md) |
| 306= | [The proposed minimum-size graphs for joint position numbers are not extremal](results/graphs-and-algorithms/wave-41-3-sparse-general-monophonic-position/PROOF.md) | Wave 41.3 | 🟡 | [Reviewed](review/reports/wave-41-3.md) |
| 306= | [Exact planar line-cover numbers: dodecahedron 9, icosahedron 15](results/discrete-geometry-and-tilings/wave-58-3-platonic-line-cover-numbers/PROOF.md) | Wave 58.3 | 🖥️ | [Reviewed](review/reports/wave-58-3.md) |
| 306= | [Weighted fractional-part and nearest-integer sums: exact constants and parity](results/number-theory-and-additive/wave-37-3-weighted-fractional-and-nearest-sums/PROOF.md) | Wave 37.3 | ⚙️ | [Reviewed](review/reports/wave-37-3.md) |
| 309 | [Avoiding flats in grids](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/lowgeometry/PROOF.md) | R178 | — | Pending |
| 310= | [Exact prescription of iterated conditional tail means, with an entire MGF](results/analysis-probability-and-optimization/wave-37-4-prescribed-conditional-tail-means/PROOF.md) | Wave 37.4 | ⬜ | [Reviewed](review/reports/wave-37-4.md) |
| 310= | [Exact covariance and uniform concentration for powers in random words](results/analysis-probability-and-optimization/wave-44-4-covariance-of-word-powers/PROOF.md) | Wave 44.4 | ⬜ | [Reviewed](review/reports/wave-44-4.md) |
| 310= | [Domatically perfect three-dimensional path grids](partials/wave-54-3-3d-domatically-perfect-grids/PROOF.md) | Wave 54.3 | 🖥️ | [Reviewed](review/reports/wave-54-3.md) |
| 310= | [Sharp convergence exponents for asymmetric Stengle interval problems](self-posed/wave-28-6-sharp-stengle-rates-asymmetric-odd-boundaries/PROOF.md) | Wave 28.6 | ⬜ | [Reviewed](review/reports/wave-28-6.md) |
| 314 | [Exact obstruction criterion and recognition for the sharp minimum-degree bound](results/graphs-and-algorithms/wave-26-6-sharp-grundy-total-degree-bound/PROOF.md) | Wave 26.6 | ⚙️ | [Reviewed](review/reports/wave-26-6.md) |
| 315 | [A degree-vector determinant formula for words without repeated bigrams](results/enumerative-combinatorics/wave-41-6-bigram-trail-determinant/PROOF.md) | Wave 41.6 | ⚙️ | [Reviewed](review/reports/wave-41-6.md) |
| 316= | [The normalized Fourier permanent converges p-adically along prime powers](self-posed/wave-48-5-cyclic-fourier-permanent-padic/PROOF.md) | Wave 48.5 | ⚙️ | [Reviewed](review/reports/wave-48-5.md) |
| 316= | [No finite-period Gaussian Ehrhart rule for odd-denominator squares](self-posed/wave-47-7-gaussian-square-no-finite-period/PROOF.md) | Wave 47.7 | ⚙️ | [Reviewed](review/reports/wave-47-7.md) |
| 318 | [Balanced gamma vectors of graded posets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/poly26/PROOF.md) | R179 | — | Pending |
| 319 | [One-pass near-optimal packing of disjoint subsequences](self-posed/wave-48-1-disjoint-subsequence-quantitative/PROOF.md) | Wave 48.1 | ⬜ | [Reviewed](review/reports/wave-48-1.md) |
| 320= | [The Archer–Laudone factor-of-three period equivalence is false](results/enumerative-combinatorics/wave-33-1-archer-laudone-fundamental-period/PROOF.md) | Wave 33.1 | ✅ | [Reviewed](review/reports/wave-33-1.md) |
| 320= | [Exact dyadic row maxima of Stern polynomials at every positive real argument](results/number-theory-and-additive/wave-13-7-stern-polynomial-row-maxima/PROOF.md) | Wave 13.7 | ⚙️ | [Reviewed](review/reports/wave-13-7.md) |
| 320= | [Which long diagonals force concurrence in a projective cube?](results/discrete-geometry-and-tilings/wave-45-7-cube-diagonal-concurrence/PROOF.md) | Wave 45.7 | ⚙️ | [Reviewed](review/reports/wave-45-7.md) |
| 323= | [A fixed symmetric power remembers the underlying permutation's cycle type](self-posed/wave-29-5-recovering-permutation-cycles-from-symmetric-powers/PROOF.md) | Wave 29.5 | ⬜ | [Reviewed](review/reports/wave-29-5.md) |
| 323= | [Balancing signs increases mixed sumsets of two same-step progressions](self-posed/wave-26-2-two-progressions-mixed-fold-monotonicity/PROOF.md) | Wave 26.2 | ⚙️ | [Reviewed](review/reports/wave-26-2.md) |
| 325 | [Divisor words](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/diophantine/divisor-words.md) | R180 | — | Pending |
| 326= | [A uniform asymptotic for ordered edge-disjoint Cayley trees](partials/wave-43-5-disjoint-cayley-trees-uniform-asymptotics/PROOF.md) | Wave 43.5 | ⚙️ | [Revised scope](review/reports/wave-43-5.md) |
| 326= | [Poisson windows for each fixed cycle rank in square-box percolation](partials/wave-47-8-percolation-fixed-cycle-rank-poisson/PROOF.md) | Wave 47.8 | ⬜ | [Reviewed](review/reports/wave-47-8.md) |
| 326= | [A change of D-finiteness at four identical compressed turns (self-posed)](self-posed/wave-36-2-grid-path-four-turns/PROOF.md) | Wave 36.2 | ⚙️ | [Reviewed](review/reports/wave-36-2.md) |
| 326= | [Minimum volume and a sharper second-dilation bound for empty simplices](self-posed/wave-51-8-empty-simplex-second-dilate-minimum/PROOF.md) | Wave 51.8 | ⚙️ | [Reviewed](review/reports/wave-51-8.md) |
| 330= | [The exact clumsy free packing number of every L-polyomino](results/discrete-geometry-and-tilings/wave-52-2-finite-free-l-classification/PROOF.md) | Wave 52.2 | 🖥️ | [Reviewed](review/reports/wave-52-2.md) |
| 330= | [The exact clumsy free packing number of every T-polyomino](results/discrete-geometry-and-tilings/wave-52-3-finite-free-t-classification/PROOF.md) | Wave 52.3 | 🖥️ | [Reviewed](review/reports/wave-52-3.md) |
| 332 | [Matching gaps in layered posets](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/polyhedral/matching.md) | R181 | — | Pending |
| 333= | [The XOR-quotient orbit diverges exactly for even divisors](results/number-theory-and-additive/wave-60-4-xor-quotient-dynamics/PROOF.md) | Wave 60.4 | ✅ | [Reviewed](review/reports/wave-60-4.md) |
| 333= | [Exact minimum cyclic-swap distance in near-linear time](bijections-and-methods/wave-35-4-circular-adjacent-swap-distance/PROOF.md) | Wave 35.4 | ⚙️ | [Reviewed](review/reports/wave-35-4.md) |
| 333= | [Face numbers of comb order polytopes by iterated pyramids](bijections-and-methods/wave-45-1-comb-order-polytope-face-lattice/PROOF.md) | Wave 45.1 | ⬜ | [Reviewed](review/reports/wave-45-1.md) |
| 336 | [Letac, an isolated point](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/probability/PROOF.md) | R183 | — | Pending |
| 337= | [A uniform asymptotic for the linear longest-increasing-subsequence tail](results/enumerative-combinatorics/wave-12-8-linear-lis-tail/PROOF.md) | Wave 12.8 | ⬜ | [Reviewed](review/reports/wave-12-8.md) |
| 337= | [A uniform Hankel positivity window for long forbidden patterns](partials/wave-6-3-stieltjes-positivity-long-patterns/PROOF.md) | Wave 6.3 | ⚙️ | [Reviewed](review/reports/wave-6-3.md) |
| 337= | [The largest caterpillar in a uniform unlabelled tree](partials/wave-47-6-caterpillar-deletion-crt/PROOF.md) | Wave 47.6 | ⚙️ | [Reviewed](review/reports/wave-47-6.md) |
| 337= | [The spectrum of robust chromatic numbers with prescribed factor values](results/graphs-and-algorithms/wave-56-6-robust-chromatic-prescribed-unions/PROOF.md) | Wave 56.6 | ⚙️ | [Reviewed](review/reports/wave-56-6.md) |
| 337= | [The smallest missing fringe subtree in a uniform unordered tree](self-posed/wave-46-6-universal-fringe-coverage-unordered-trees/PROOF.md) | Wave 46.6 | ⚙️ | [Reviewed](review/reports/wave-46-6.md) |
| 342 | [Seaweed tails](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/enumeration/SEAWEEDS.md) | R182 | — | Pending |
| 343 | [The greedy one-common-bit sequence is a permutation](results/enumerative-combinatorics/wave-60-2-one-common-bit-greedy-permutation/PROOF.md) | Wave 60.2 | ⬜ | [Reviewed](review/reports/wave-60-2.md) |

### T10. Solid scoped contributions

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 344 | [Stronger obstructions for divisor-word witnesses](partials/wave-60-8-mo372973-divisor-word-growth/PROOF.md) | Wave 60.8 | ⬜ | [Reviewed](review/reports/wave-60-8.md) |
| 345= | [Neither domatic-game union invariant is determined by the four inputs](results/graphs-and-algorithms/wave-54-5-domatic-union-invariants/PROOF.md) | Wave 54.5 | 🟡 | [Reviewed](review/reports/wave-54-5.md) |
| 345= | [Convex polyominoes with the same projections can have different rook polynomials](results/enumerative-combinatorics/wave-34-8-rook-polynomial-projections/PROOF.md) | Wave 34.8 | 🟡 | [Reviewed](review/reports/wave-34-8.md) |
| 345= | [The specified dodecahedral tiling of Euclidean space is impossible](bijections-and-methods/wave-55-4-dodecahedral-tiling-spherical-remetricization/PROOF.md) | Wave 55.4 | ⬜ | [Reviewed](review/reports/wave-55-4.md) |
| 348= | [A direct statistic for the middle two Springer deformations](bijections-and-methods/wave-13-2-springer-parity-deformations/PROOF.md) | Wave 13.2 | ⬜ | [Reviewed](review/reports/wave-13-2.md) |
| 348= | [Exact track algorithms for restricted permutations](bijections-and-methods/wave-35-3-restricted-permutations-track-algorithms/PROOF.md) | Wave 35.3 | ⚙️ | [Reviewed](review/reports/wave-35-3.md) |
| 348= | [Every lattice of height at most three has a left-linear NCI construction](self-posed/wave-40-2-height-three-lattices-left-linear-nci/PROOF.md) | Wave 40.2 | ⚙️ | [Reviewed](review/reports/wave-40-2.md) |
| 351= | [The number of holes is a W\[1\]-hard parameter for weak-outerstring independent set](partials/wave-16-3-weak-outerstring-hole-hardness/PROOF.md) | Wave 16.3 | ⚙️ | [Repaired](review/reports/wave-16-3.md) |
| 351= | [Consecutive weights on an arithmetic progression: the one-hole classification](results/number-theory-and-additive/wave-48-7-consecutive-weight-spectra/PROOF.md) | Wave 48.7 | 🟡 | [Reviewed](review/reports/wave-48-7.md) |
| 351= | [Descent-refined rationality for every finitely based proper Catalan-word class](results/enumerative-combinatorics/wave-11-bp-catalan-descent-panel/PROOF.md) | Wave 11.B' | ⬜ | [Reviewed](review/reports/wave-11-bp.md) |
| 351= | [The first three binary nice-position conjectures](results/enumerative-combinatorics/wave-50-4-binary-clustered-nice-position-counts/PROOF.md) | Wave 50.4 | ⚙️ | [Revised scope](review/reports/wave-50-4.md) |
| 355 | [Dividing a nonnegative difference of Gaussian products can create a negative coefficient](results/enumerative-combinatorics/wave-44-3-gaussian-quotient-counterexamples/PROOF.md) | Wave 44.3 | 🟢 | [Reviewed](review/reports/wave-44-3.md) |
| 356= | [Uniform finite local complexity for triangle-seeded Ammann–Beenker iterates](results/discrete-geometry-and-tilings/wave-53-5-ammann-beenker-uniform-flc/PROOF.md) | Wave 53.5 | ⬜ | [Reviewed](review/reports/wave-53-5.md) |
| 356= | [The exact extremizers for Cayley completion and Cayley edit distance](results/graphs-and-algorithms/wave-17-3-cayley-completion-extremizers/PROOF.md) | Wave 17.3 | 🟡 | [Reviewed](review/reports/wave-17-3.md) |
| 356= | [Balanced upper-set recursion still has superpolynomially many distinct inputs](results/posets-and-topology/wave-42-3-balanced-poset-memoization/PROOF.md) | Wave 42.3 | ⬜ | [Reviewed](review/reports/wave-42-3.md) |
| 356= | [A polynomial whose unit-distance graph has chromatic number four](results/graphs-and-algorithms/wave-43-3-four-chromatic-polynomial-curve/PROOF.md) | Wave 43.3 | 🖥️ | [Reviewed](review/reports/wave-43-3.md) |
| 360= | [An exact enumeration of unlabeled noncomplementary-neighborhood graphs](results/graphs-and-algorithms/wave-10-1-gessel-noncomplementary-unlabeled/PROOF.md) | Wave 10.1 | ⚙️ | [Reviewed](review/reports/wave-10-1.md) |
| 360= | [The exact lattice-point spectrum of a rotated integer-side square](results/discrete-geometry-and-tilings/wave-46-4-rotated-square-lattice-spectrum/PROOF.md) | Wave 46.4 | ⚙️ | [Reviewed](review/reports/wave-46-4.md) |
| 362= | [Every inverse-Gray sequence graph is planar, with treewidth at most three](self-posed/wave-57-6-inverse-gray-sequence-graph-planarity/PROOF.md) | Wave 57.6 | ⚙️ | [Reviewed](review/reports/wave-57-6.md) |
| 362= | [Toroidal ribbon height parity is controlled by Fourier twists](self-posed/wave-49-6-toroidal-ribbon-height-parity/PROOF.md) | Wave 49.6 | ⚙️ | [Reviewed](review/reports/wave-49-6.md) |
| 364 | [Letac, three points](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/probability/spacing-four.md) | R184 | — | Pending |

### T11. Specialized completions and partials

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 365 | [Noncomplete graphs with all prescribed neighborhood color classes](results/graphs-and-algorithms/wave-46-1-neighborhood-color-class/PROOF.md) | Wave 46.1 | 🟡 | [Reviewed](review/reports/wave-46-1.md) |
| 366 | [A domination bound for identifying codes beyond trees](results/graphs-and-algorithms/wave-24-5-identifying-codes-bipartite-domination/PROOF.md) | Wave 24.5 | ⚙️ | [Reviewed](review/reports/wave-24-5.md) |
| 367= | [Up to seven vertices per substitution template](partials/wave-2-4-directed-p4-seven-templates/PROOF.md) | Wave 2.4 | 🖥️ | [Reviewed](review/reports/wave-2-4.md) |
| 367= | [Sharp cycle-parity growth at a fixed weak-dual leaf count](partials/wave-54-4-weak-dual-leaf-cycle-ratios/PROOF.md) | Wave 54.4 | ⬜ | [Reviewed](review/reports/wave-54-4.md) |
| 367= | [Linear modulus error for semimagic permutation length](partials/wave-54-1-semimagic-quadratic-modulus-error/PROOF.md) | Wave 54.1 | ⚙️ | [Reviewed](review/reports/wave-54-1.md) |
| 370 | [The exact extremizers of prime-field subset parity bias](self-posed/wave-45-4-parity-bias-exact-extremizers/PROOF.md) | Wave 45.4 | ⬜ | [Reviewed](review/reports/wave-45-4.md) |
| 371 | [A uniform triangular prism needs five integer coordinates](results/discrete-geometry-and-tilings/wave-52-8-uniform-triangular-prism-minimum-dimension/PROOF.md) | Wave 52.8 | ✅ | [Reviewed](review/reports/wave-52-8.md) |
| 372 | [Which graded sets admit a symmetric interval enumerator?](results/posets-and-topology/wave-53-8-schur-positive-interval-posets/PROOF.md) | Wave 53.8 | ⬜ | [Reviewed](review/reports/wave-53-8.md) |
| 373= | [The sharp fixed-size error for two-sided permutation-subset orbits](results/enumerative-combinatorics/wave-13-6-two-sided-permutation-orbit-asymptotics/PROOF.md) | Wave 13.6 | ⬜ | [Repaired](review/reports/wave-13-6.md) |
| 373= | [Mean crossword rook counts from dilute corrections to intermediate density](results/enumerative-combinatorics/wave-32-2-sparse-crossword-rooks-supercritical/PROOF.md) | Wave 32.2 | 🖥️ | [Reviewed](review/reports/wave-32-2.md) |
| 373= | [Exact enumeration and growth of binary simultaneous cores](results/enumerative-combinatorics/wave-46-7-dyadic-simultaneous-core-counts/PROOF.md) | Wave 46.7 | ⚙️ | [Reviewed](review/reports/wave-46-7.md) |
| 376 | [Pair-labelled graphs](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/pairs/PROOF.md) | R185 | — | Pending |
| 377= | [Crown gamma vectors cannot be face vectors of flag complexes](results/posets-and-topology/wave-17-6-crown-gamma-complex-obstruction/PROOF.md) | Wave 17.6 | 🟡 | [Reviewed](review/reports/wave-17-6.md) |
| 377= | [Order 12 for every size in Burcroff–Defant Question 7.1](results/graphs-and-algorithms/wave-54-2-strong-avoidance-order-12/PROOF.md) | Wave 54.2 | ⚙️ | [Reviewed](review/reports/wave-54-2.md) |
| 377= | [A strict improvement to the first-moment upper exponent for LIS multiplicity](results/enumerative-combinatorics/wave-37-2-lis-multiplicity-upper-exponent/PROOF.md) | Wave 37.2 | ⬜ | [Reviewed](review/reports/wave-37-2.md) |
| 380 | [Curved patches in the quantitative Helly problem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/curved.md) | R186 · P9e | — | Pending |
| 381= | [Permuted square dot products: alternative ring proof and exact field threshold](results/number-theory-and-additive/wave-48-6-permuted-squares-all-residues/PROOF.md) | Wave 48.6 | 🖥️ | [Reviewed](review/reports/wave-48-6.md) |
| 381= | [Minimum-swap grouping is NP-complete with one scattered symbol](self-posed/wave-47-5-grouping-one-scattered-symbol/PROOF.md) | Wave 47.5 | ⚙️ | [Reviewed](review/reports/wave-47-5.md) |
| 383 | [Exact nonrepetitive coloring polynomial for all trees of diameter at most five](partials/wave-12-3-nonrepetitive-diameter-five/PROOF.md) | Wave 12.3 | ⚙️ | [Reviewed](review/reports/wave-12-3.md) |
| 384= | [Crowding vanishing and the size-excess-two top coefficient](projects/speyer-g-polynomial-and-panzer-n2/proofs/crowding.md) | P2k | ⚙️ | [Reviewed](review/reports/p2k.md) |
| 384= | [Composite graded fillers and prime-carry congruences](projects/sarkozy-sos-problem-7-1/mixed-sign-composite-graded-fillers.md) | P3f | ⚙️ | [Reviewed](review/reports/p3f.md) |
| 386= | [A quadratic-time recurrence and an asymptotic for strictly alternating doubled multisets](results/enumerative-combinatorics/wave-33-8-strict-alternating-doubled-multisets/PROOF.md) | Wave 33.8 | ⚙️ | [Reviewed](review/reports/wave-33-8.md) |
| 386= | [A faster exact recursion for parity-alternating 321- and 123-avoiders](results/enumerative-combinatorics/wave-43-7-parity-alternating-321-avoiders/PROOF.md) | Wave 43.7 | ⚙️ | [Reviewed](review/reports/wave-43-7.md) |
| 388 | [Subsequence covers by words](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/cross/words.md) | R187 | — | Pending |
| 389= | [Two-ray, line-color and interface proof tools](projects/speyer-g-polynomial-and-panzer-n2/exact-tools/README.md) | P2i | ⚙️ | [Reviewed](review/reports/p2i.md) |
| 389= | [Binary rank-seven quintic in specified triangle patterns](projects/speyer-g-polynomial-and-panzer-n2/rank-seven-conditional/README.md) | P2j | 🖥️ | [Revised scope](review/reports/p2j.md) |
| 391= | [Rank-six quartic: proposed completion](projects/speyer-g-polynomial-and-panzer-n2/rank-six/rank-six-audit-map.md) | P2g | ⚙️ | [⚠ Open gap](review/reports/p2g.md) |
| 391= | [Balanced antepenultimate proof chain](projects/speyer-g-polynomial-and-panzer-n2/balanced/README.md) | P2h | ⚙️ | [⚠ Open gap](review/reports/p2h.md) |

### T12. Focused refinements

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 393 | [A formal-power-series proof of de Bruijn's Stirling coefficient identity](bijections-and-methods/wave-9-1-gessel-de-bruijn-formal-proof/PROOF.md) | Wave 9.1 | ⚙️ | [Reviewed](review/reports/wave-9-1.md) |
| 394= | [A noninductive proof of the unique-disjointness rectangle bound](bijections-and-methods/wave-10-6-unique-disjointness-noninductive/PROOF.md) | Wave 10.6 | ⚙️ | [Reviewed](review/reports/wave-10-6.md) |
| 394= | [An involutive proof of the two-antichain proper-merging formula](bijections-and-methods/wave-13-1-antichain-merging-involution/PROOF.md) | Wave 13.1 | ⬜ | [Reviewed](review/reports/wave-13-1.md) |
| 394= | [Three explicit descent-preserving bijections for Catalan words](bijections-and-methods/wave-11-g-catalan-2018-descent-bijections/PROOF.md) | Wave 11.G | ⚙️ | [Reviewed](review/reports/wave-11-g.md) |
| 394= | [Lattice polygons as lattice points in double pyramids](bijections-and-methods/wave-52-7-polygon-lattice-double-pyramids/PROOF.md) | Wave 52.7 | ⚙️ | [Reviewed](review/reports/wave-52-7.md) |
| 398= | [Exact probability for a p-adic random image with two subgroup constraints](results/algebra-and-coding/wave-53-4-sato-haar-matrix-subgroups/PROOF.md) | Wave 53.4 | ⚙️ | [Reviewed](review/reports/wave-53-4.md) |
| 398= | [The pointwise sign of the odd-power cosine convolution](results/analysis-probability-and-optimization/wave-34-4-discrete-cosine-convolution-sign/PROOF.md) | Wave 34.4 | ⚙️ | [Reviewed](review/reports/wave-34-4.md) |
| 400= | [Periodic mixtures for every rectangular rotation coding](partials/wave-55-7-rectangle-coding-periodic-mixtures/PROOF.md) | Wave 55.7 | ⚙️ | [Reviewed](review/reports/wave-55-7.md) |
| 400= | [Short exchanges for even extremal path partitions](partials/wave-16-7-even-extremal-path-partitions/PROOF.md) | Wave 16.7 | ⬜ | [Reviewed](review/reports/wave-16-7.md) |
| 400= | [A sharp linear bound for equilateral subgroups of the geodesic l1 and l2 tori](partials/wave-14-7-equilateral-torus-subgroups/PROOF.md) | Wave 14.7 | ⚙️ | [Reviewed](review/reports/wave-14-7.md) |
| 403= | [Exposed weight fibers: positivity is equivalent to being a join](partials/wave-15-4-weighted-ehrhart-exposed-fibers/PROOF.md) | Wave 15.4 | ⚙️ | [Reviewed](review/reports/wave-15-4.md) |
| 403= | [(4321,4231)-avoiding involutions: F(x, y₀) is not D-finite for any fixed y₀ > 0](results/enumerative-combinatorics/wave-20-4-involutions-4321-4231-non-d-finite/PROOF.md) | Wave 20.4 | ⬜ | [Reviewed](review/reports/wave-20-4.md) |
| 405= | [Pair-labelled graphs with small local nonedge matchings](partials/wave-49-4-pair-labelled-graph-edge-bounds/PROOF.md) | Wave 49.4 | ⚙️ | [Reviewed](review/reports/wave-49-4.md) |
| 405= | [A 4/3 obstruction to multiplicative equitable coloring](partials/wave-18-2-equitable-block-graph-four-thirds/PROOF.md) | Wave 18.2 | ⚙️ | [Reviewed](review/reports/wave-18-2.md) |
| 407= | [The full fixed-point law of a nearly increasing permutation](self-posed/wave-31-6-near-increasing-fixed-point-law/PROOF.md) | Wave 31.6 | ⚙️ | [Reviewed](review/reports/wave-31-6.md) |
| 407= | [Many strongly balanced graphs of logarithmic girth at every fixed sparse density](self-posed/wave-48-3-many-strongly-balanced-graphs/PROOF.md) | Wave 48.3 | ⬜ | [Reviewed](review/reports/wave-48-3.md) |
| 407= | [Reverse-complement windows: parity correction and a sharp exponential count](self-posed/wave-49-3-reverse-complement-window-probability/PROOF.md) | Wave 49.3 | ⬜ | [Reviewed](review/reports/wave-49-3.md) |
| 407= | [The asymptotic constant 1/8 for 321-avoiding two-level alpha-comb extensions](results/enumerative-combinatorics/wave-32-5-alpha-comb-two-level-321-asymptotic/PROOF.md) | Wave 32.5 | ⚙️ | [Revised scope](review/reports/wave-32-5.md) |
| 411= | [The Hopkins–Weiler hill inequality: when it is strict](results/graphs-and-algorithms/wave-5-5-poset-hill-strictness/PROOF.md) | Wave 5.5 | ⚙️ | [Reviewed](review/reports/wave-5-5.md) |
| 411= | [A generating function and root obstructions for semipermutation Eulerian numbers](results/enumerative-combinatorics/wave-37-8-semipermutation-eulerian-transform/PROOF.md) | Wave 37.8 | ⚙️ | [Reviewed](review/reports/wave-37-8.md) |
| 411= | [A direct formula for XOR triples of upper binary intervals](results/number-theory-and-additive/wave-44-2-dyadic-xor-interval-correlation/PROOF.md) | Wave 44.2 | ⬜ | [Reviewed](review/reports/wave-44-2.md) |
| 414= | [A linear lower bound for the word version of de Bruijn–Erdős](partials/wave-35-6-de-bruijn-erdos-for-words-linear/PROOF.md) | Wave 35.6 | ⬜ | [Reviewed](review/reports/wave-35-6.md) |
| 414= | [Dense unlabelled graphs with a prescribed number of components](partials/wave-48-4-dense-unlabelled-graphs-components/PROOF.md) | Wave 48.4 | ⚙️ | [Reviewed](review/reports/wave-48-4.md) |
| 414= | [Sharp certificate and atlas tradeoffs for product posets](partials/wave-17-4-poset-grid-atlas-tradeoff/PROOF.md) | Wave 17.4 | ⚙️ | [Reviewed](review/reports/wave-17-4.md) |
| 417= | [A period-two atom of length twelve (in fact, a pair)](partials/wave-12-2-fundamental-period-two-counterexample/PROOF.md) | Wave 12.2 | 🟡 | [Reviewed](review/reports/wave-12-2.md) |
| 417= | [The Ahlswede–Cai–Zhang formula for exact cross-intersection sizes 3 through 12](partials/wave-36-3-uniform-cross-intersections-through-twelve/PROOF.md) | Wave 36.3 | 🖥️ | [Reviewed](review/reports/wave-36-3.md) |
| 419= | [The extremal and near-extremal cross-exact-one pairs](self-posed/wave-34-5-cross-one-extremizers/PROOF.md) | Wave 34.5 | ⚙️ | [Reviewed](review/reports/wave-34-5.md) |
| 419= | [The first correction for a random grid permutation with no preserved adjacency](self-posed/wave-60-3-directed-grid-overlap-sharp-asymptotics/PROOF.md) | Wave 60.3 | ⚙️ | [Reviewed](review/reports/wave-60-3.md) |

### T13. Narrow exact results

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 421= | [A fixed transfer for bounded signed displacement, and no higher R-match](results/enumerative-combinatorics/wave-10-7-signed-displacement-no-pop-match/PROOF.md) | Wave 10.7 | ⚙️ | [Reviewed](review/reports/wave-10-7.md) |
| 421= | [An exact two-rank formula for the number of odd descent-set counts](results/enumerative-combinatorics/wave-34-3-descent-set-odd-count/PROOF.md) | Wave 34.3 | ⚙️ | [Reviewed](review/reports/wave-34-3.md) |
| 421= | [The asymptotic for doubly alternating permutations](results/enumerative-combinatorics/wave-34-7-doubly-alternating-asymptotic/PROOF.md) | Wave 34.7 | ⚙️ | [Reviewed](review/reports/wave-34-7.md) |
| 424= | [The domination number of C(269;1,12) is 56](results/graphs-and-algorithms/wave-49-8-circulant-jump12-exact-on-4-mod-5/PROOF.md) | Wave 49.8 | 🖥️ | [Reviewed](review/reports/wave-49-8.md) |
| 424= | [The exact multiset dimension of height-four king strips](results/graphs-and-algorithms/wave-52-5-king-strips-height-four/PROOF.md) | Wave 52.5 | 🖥️ | [Reviewed](review/reports/wave-52-5.md) |
| 424= | [A circulant whose nonzero adjacency determinant survives every vertex deletion](results/graphs-and-algorithms/wave-35-7-adjacency-determinant-every-vertex/PROOF.md) | Wave 35.7 | ⚙️ | [Reviewed](review/reports/wave-35-7.md) |
| 427 | [Double fundamental bijection](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/diophantine/period-two.md) | R188 | — | Pending |
| 428 | [No single partially ordered pattern counts marked ternary compositions](results/enumerative-combinatorics/wave-10-8-ternary-composition-levels-no-pop/PROOF.md) | Wave 10.8 | ⬜ | [Reviewed](review/reports/wave-10-8.md) |
| 429= | [Closed-form local multiset dimension of bare theta graphs](results/graphs-and-algorithms/wave-52-4-bicyclic-local-multiset/PROOF.md) | Wave 52.4 | 🖥️ | [Revised scope](review/reports/wave-52-4.md) |
| 429= | [Oppositely nested palettes minimize bipartite list-edge-coloring counts](self-posed/wave-58-2-oppositely-nested-vertex-palettes/PROOF.md) | Wave 58.2 | ⬜ | [Reviewed](review/reports/wave-58-2.md) |
| 429= | [Packing total coloring of complete multipartite graphs](results/graphs-and-algorithms/wave-24-6-packing-total-cones/PROOF.md) | Wave 24.6 | ⚙️ | [⚠ Refuted claims](review/reports/wave-24-6.md) |
| 432= | [An exact recurrence for Williams's cyclic edge labels](results/enumerative-combinatorics/wave-53-2-williams-cyclic-labelings/PROOF.md) | Wave 53.2 | ⚙️ | [Reviewed](review/reports/wave-53-2.md) |
| 432= | [The four-record enumerator of alternating permutations](results/enumerative-combinatorics/wave-56-1-four-records-on-alternating-permutations/PROOF.md) | Wave 56.1 | ⚙️ | [Reviewed](review/reports/wave-56-1.md) |
| 432= | [Balanced binary arrays: asymptotic with its first correction](results/enumerative-combinatorics/wave-12-7-six-column-margins/PROOF.md) | Wave 12.7 | ⚙️ | [Reviewed](review/reports/wave-12-7.md) |
| 432= | [First-moment asymptotics for 132 and 312 occurrences on (12;1→3)-avoiders](results/enumerative-combinatorics/wave-51-1-fu-yang-arrow-avoider-triple-series/PROOF.md) | Wave 51.1 | ⚙️ | [Reviewed](review/reports/wave-51-1.md) |
| 436 | [Which composition ideals have the same subword enumerator?](self-posed/wave-32-1-composition-ideal-enumerator-classification/PROOF.md) | Wave 32.1 | ⚙️ | [Reviewed](review/reports/wave-32-1.md) |

### T14. Companions and limited advances

| Rank | Contribution | ID | Status | Review |
|---:|---|---|:---:|---|
| 437 | [Barriers to local repair](projects/colorful-convex-partitions/19-characteristic-barrier.md) | P1f | 🖥️ | [Reviewed](review/reports/p1f.md) |
| 438= | [Granvik's odd-column row sums have sixteen or seventeen zeros](results/number-theory-and-additive/wave-57-7-granvik-odd-row-sums/PROOF.md) | Wave 57.7 | ⬜ | [Reviewed](review/reports/wave-57-7.md) |
| 438= | [Signed Eulerian subgraphs in a union of two directed Hamiltonian cycles](partials/wave-6-5-hamiltonian-eulerian-exact-mean/PROOF.md) | Wave 6.5 | ⚙️ | [Reviewed](review/reports/wave-6-5.md) |
| 438= | [Finite extremal obstructions for the distinguishing index](partials/wave-49-7-distinguishing-index-extremal-core/PROOF.md) | Wave 49.7 | 🖥️ | [Reviewed](review/reports/wave-49-7.md) |
| 441= | [Exact enumeration of the size-five equal-line-sum triangular arrays](results/enumerative-combinatorics/wave-12-5-triangular-arrays-exact/PROOF.md) | Wave 12.5 | ⚙️ | [Reviewed](review/reports/wave-12-5.md) |
| 441= | [The STS(9) = AG(2,3) incidence graph has complex minimum semidefinite rank 15](results/graphs-and-algorithms/wave-32-8-deaett-hall-affine-plane-minimum-rank/PROOF.md) | Wave 32.8 | ⚙️ | [Reviewed](review/reports/wave-32-8.md) |
| 441= | [The common points of many pencils of lines](results/discrete-geometry-and-tilings/wave-47-1-common-points-of-pencils/PROOF.md) | Wave 47.1 | ⬜ | [Reviewed](review/reports/wave-47-1.md) |
| 444= | [The maximum letter at position j of the least necklace rotation](bijections-and-methods/wave-44-7-necklace-fixed-max-position/PROOF.md) | Wave 44.7 | ⚙️ | [Reviewed](review/reports/wave-44-7.md) |
| 444= | [The dyadic block formula and the A078121 row identity](bijections-and-methods/wave-50-1-non-squashing-dyadic-row-polynomials/PROOF.md) | Wave 50.1 | ⚙️ | [Reviewed](review/reports/wave-50-1.md) |
| 444= | [Real-rooted order polytopes of layered posets with matching gaps (Wave 7 #7)](partials/wave-7-7-graded-poset-matching-gaps-real-roots/PROOF.md) | Wave 7.7 | ⬜ | [Reviewed](review/reports/wave-7-7.md) |
| 444= | [Sparse exact-size homology sectors on the square torus](results/posets-and-topology/wave-47-4-sparse-homology-sectors-of-torus/PROOF.md) | Wave 47.4 | ⬜ | [Reviewed](review/reports/wave-47-4.md) |
| 448= | [The sharp four-special-direction threshold persists over prime-power fields](self-posed/wave-20-5-four-special-directions-prime-powers/PROOF.md) | Wave 20.5 | 🖥️ | [Reviewed](review/reports/wave-20-5.md) |
| 448= | [Finite-size reversal in the Mallows fixed-point curve](self-posed/wave-49-5-mallows-odd-finite-nonmonotonicity/PROOF.md) | Wave 49.5 | ⬜ | [Reviewed](review/reports/wave-49-5.md) |
| 450= | [Complete finite matroid replays](projects/speyer-g-polynomial-and-panzer-n2/finite/AUDIT.md) | P2l | 🖥️ | [Reviewed](review/reports/p2l.md) |
| 450= | [Quartic finite lifts, protected fillers and repair obstructions](projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-universal-clean-lift.md) | P3g | 🖥️ | [Reviewed](review/reports/p3g.md) |
| 452= | [Integral diagonal forms of powers of the ribbon transition minus identity](self-posed/wave-39-3-ribbon-transition-integral-powers/PROOF.md) | Wave 39.3 | ⚙️ | [Reviewed](review/reports/wave-39-3.md) |
| 452= | [The V-poset product has nonnegative integer coefficients for all parameters](partials/wave-4-7-v-poset-general-positivity/PROOF.md) | Wave 4.7 | ⚙️ | [Reviewed](review/reports/wave-4-7.md) |
| 454 | [Counting connected vertex orderings on split graphs: verification companion](results/graphs-and-algorithms/wave-41-7-sweepout-counting-hardness/PROOF.md) | Wave 41.7 | ⚙️ | [Reviewed](review/reports/wave-41-7.md) |
<!-- generated:ranking:end -->

## Project ranking

These ranks compare the 17 projects as a whole. A shared argument counts once, with extra weight for genuinely different questions or methods. The final column links to each project's highest-ranked contribution. See [the reasoning behind the project order](integration/PROJECTS.md) and the [new chapter map](integration/PLACEMENT.md).

<!-- generated:projects:begin -->
| Rank | ID | Project | Rows | Pending review | Highest contribution |
|---:|---|---|---:|---:|---|
| 1 | P5 | Monotone subsequences of walks | 7 | 7 | [R009](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/walks/logarithms.md) · 1 |
| 2 | P4 | Fractional Brownian persistence and conditioning | 11 | 11 | [R024](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/fractional/IFBM.md) · 6= |
| 3 | P6 | Linear extensions and order polytopes | 10 | 10 | [R012](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/extensions/entropy.md) · 10 |
| 4= | P8 | Random sandpiles and Smith laws | 5 | 5 | [R002](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebranew/window.md) · 11= |
| 4= | P10 | Brownian ranks and first passage | 8 | 8 | [R016](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ranks/ranks.md) · 13 |
| 6 | P7 | Extremal booksize | 9 | 9 | [R023](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/deficit/PROOF.md) · 16 |
| 7= | P16 | Prime supports and deletion thresholds | 2 | 2 | [R015](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/support/PROOF.md) · 8 |
| 7= | P15 | Discrepancy of digital and hybrid sequences | 7 | 7 | [R065](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/netlower/general.md) · 14= |
| 9 | P3 | Sárközy–Sós representation counts | 7 | 0 | [P3a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20be85c9a0e9e6b47c184e6e82b37381409c58fa/projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) · 24 |
| 10= | P11 | Divisors in intervals | 3 | 3 | [R025](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/ford/PROOF.md) · 21= |
| 10= | P9 | Quantitative Helly numbers | 5 | 5 | [R005](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/geom26/all.md) · 21= |
| 12 | P12 | Random polynomial critical points | 2 | 2 | [R043](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/weyl/PROOF.md) · 30 |
| 13= | P14 | Random matching counts modulo integers | 5 | 5 | [R047](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/algebra/PROOF.md) · 49 |
| 13= | P1 | Colorful convex partitions | 7 | 1 | [P1a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20be85c9a0e9e6b47c184e6e82b37381409c58fa/projects/colorful-convex-partitions/02-prime-groups.md) · 46 |
| 15 | P2 | Speyer coefficients and Panzer identities | 13 | 1 | [P2a](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20be85c9a0e9e6b47c184e6e82b37381409c58fa/projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md) · 58 |
| 16= | P17 | High dimensional Poisson cells | 3 | 3 | [R039](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/early/poisson/poisson.md) · 87= |
| 16= | P13 | Coplanarity on smooth manifolds | 3 | 3 | [R139](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/20ebe00c78675f5a0b2d9b1590d378f3c042030f/research/extremal/six.md) · 64 |
<!-- generated:projects:end -->

## Results by field

The totals cover both collections. Field links open the original subject indexes. For the additions, use the [placement guide](integration/PLACEMENT.md) or filter the [combined data](integration/ranking.tsv) by field.

<!-- generated:fields:begin -->
| Field | Results | Methods | Partials | Self-posed | Project groups | Total |
|---|---:|---:|---:|---:|---:|---:|
| [Permutations, Words & Enumeration](results/enumerative-combinatorics/README.md) | 54 | 7 | 10 | 14 | 1 | 86 |
| [Graphs, Algorithms & Games](results/graphs-and-algorithms/README.md) | 56 | 2 | 26 | 9 | 9 | 102 |
| [Discrete Geometry & Tilings](results/discrete-geometry-and-tilings/README.md) | 23 | 3 | 10 | 5 | 18 | 59 |
| [Posets, Set Systems & Topology](results/posets-and-topology/README.md) | 15 | 3 | 12 | 4 | 22 | 56 |
| [Number Theory & Additive Combinatorics](results/number-theory-and-additive/README.md) | 20 | 1 | 10 | 3 | 18 | 52 |
| [Algebra & Coding](results/algebra-and-coding/README.md) | 13 | 1 | 7 | 6 | 11 | 38 |
| [Analysis, Probability & Optimization](results/analysis-probability-and-optimization/README.md) | 20 | 0 | 8 | 5 | 28 | 61 |
| **Total** | 201 | 17 | 83 | 46 | 107 | 454 |
<!-- generated:fields:end -->

## Review status

<!-- generated:review-status:begin -->
| Repository review | Contributions |
|---|---:|
| VERIFIED | 253 |
| PENDING | 188 |
| SCOPE-CHANGED | 6 |
| VERIFIED-AFTER-REPAIR | 4 |
| GAP-OPEN | 2 |
| REFUTED | 1 |
<!-- generated:review-status:end -->

These are repository AI review verdicts. The [review protocol](review/README.md) and [ledger](review/LEDGER.md) describe the checks behind the 266 reports. A pending entry has no repository verdict. See the [formalization guide](formalization/SCOPES.md) for what Lean checks.

### Replaying the checks

For the original collection, install the dependencies and run the replay script in a clean checkout. Use a separate output file to keep the recorded baseline intact.

~~~bash
python3 -m pip install -r review/requirements.txt
bash review/tools/replay_all.sh /tmp/kiwi-replay.tsv
~~~

Compare the output with the [original baseline](review/replay-baseline.tsv) and [archive requests](review/ARCHIVE-REQUESTS.md). A successful run only records that a script finished. For December work, follow the instructions in the linked drafts. The combined replay audit is pending.

## Why this repository exists & how it was built

The maintainer started with three multi-theorem projects to test AI models on open mathematical problems, then expanded the search to standalone questions. The original release used GPT-6.2 through Dot for proof development and internal review, with Gemini 4 Neon helping organize, prune and check sources. Earlier contributions by @aadrianvv to Cinna Davis’s [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) are excluded from this collection. See the original [methodology](METHODOLOGY.md) and [exclusions](EXCLUSIONS.md).

## License

Proofs and text are released under **CC BY 4.0**. Code and verification scripts are released under **MIT**. See [LICENSE](LICENSE).
