# Ranking decisions after the literature check

[Combined ranking](../RANKING.md) — [Projects](../projects/README.md) — [Current and earlier ranks](ranking.tsv) — [Proposal 03](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bef18e99a29136a644cb8d31ac453661c21a2c26/integration/RANKING.md) — [Original comparison of the 188](fable.tsv) — [Proposal 02 notes](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/9ff725d086477dd8d2127e9c291bf0909e8e51a3/integration/COMPARISON.md)

## Unranked entries

The following entries from the original collection are outside the combined ranking. Their sources and review reports remain available. No chapter codes were reassigned.

| ID | Reason |
|---|---|
| [W2.6](../review/reports/wave-2-6.md#5-prior-work) | [Dong, Paper 28](https://github.com/Horace-Maxwell/ai4math-results/blob/6334a95f2e0c2396f492f3476c1d4ce80e4106ab/papers/quantitative-helly-five/note.tex) contains the five-point Helly theorem in all dimensions, including formal statements for both extrema. The [local proof](../partials/wave-2-6-helly-five-all-dimensions/PROOF.md) remains available with its ✅ [Lean replay](../formalization/replays/check-wave2-6.sh) and a different four-dimensional witness. |
| [W36.3](../review/reports/wave-36-3.md) | [R011](../results/posets-and-topology/r011-ahlswede-cai-zhang-constant-union-conjecture/PROOF.md) includes the bound for intersection sizes 3 through 12 and reuses the reductions. The [special case](../partials/wave-36-3-uniform-cross-intersections-through-twelve/PROOF.md) retains its own review. The general theorem awaits review. |
| [W24.6](../review/reports/wave-24-6.md) | The cone formula fails for a fan on four rim vertices (9 colours suffice, prediction 10) and a wheel on five (12 suffice, prediction 13). The complete multipartite formula and criticality classification survived review. We have left that narrower extension unranked. |
| [P2g](../review/reports/p2g.md) | The rank-six quartic argument still needs a mixed Chern comparison and two further steps. P2a–P2c already cover the other coefficients. |
| [P2h](../review/reports/p2h.md) | The balanced case has a proposed proof. Review checked the reduction, but key geometric and counting lemmas remain unchecked. |

## Changes near the top

The [scope notes](../review/PRIOR-WORK.md#leading-results-and-related-work) separate earlier results from the proposed advances. The previous ranks below refer to the combined list before this check. Earlier campaign estimates remain in the data.

| ID | Previous | Current | Reason |
|---|---:|---:|---|
| R011 | 2 | 3 | The missing sizes and equality cases still carry substantial weight. R007 addresses two open rates together and takes second place alone. |
| P6a | 10 | 7 | Both density extremals move ahead of results with narrower extensions or unresolved overlap. |
| P16a | 8 | 8 | Retain the polynomial exponent while flagging possible prior work on two companion regimes. |
| P5e | 11 | 10 | Both dimension inequalities are strict improvements. |
| P10a | 14 | 11 | The proposed limiting coefficient is separated from the published prediction. |
| P4b | 6 | 12 | Molchan anticipated the failure conditionally. Unconditional strictness and the local estimate remain substantial. |
| P8a | 11 | 13 | The critical window goes beyond an earlier theorem that already identified the role of connectivity. |
| P10c | 13 | 14 | The source already gave the weak cone comparison and numerical evidence of a gap. |
| P15c | 14 | 16 | Earlier subclasses were known. The fixed-quality result addresses Larcher’s weaker alternative. |
| P9a | 21 | 20 | The absolute constant covers the full two-parameter question. P11a remains at 21 because earlier estimates already undermine the polynomial form of Ford’s prediction. |
| P6c | 18 | 26 | The classification extends past Fishburn’s published cutoff. The entire linear range cannot be credited as new. |

## Project order and companion results

Project order is evaluated separately from individual chapters. The [project comparison](../projects/README.md) moves P10 from sixth to joint fourth with P8. P7 moves to sixth. P10 addresses distinct predictions about origin ranks and avoiding leadership. P7 has its own breadth, including equality cases and higher Turán thresholds. Its eight chapters in the first 97 share more of their underlying extremal problem.

**R001 ranks 22nd and P5b 27th.** The relevant comparison is the extra conclusion each draft contributes. W3.7 prescribes periods. R001 asks which coefficient fluctuations can occur with exact face indices, gives a classification up to a common scale and addresses simultaneous period collapse. In contrast, the [walk overview](../projects/monotone-subsequences-of-walks/p5a-centered-walks.md) uses P5b’s upper bound in its own continuous case. P5b receives credit for that argument and the direct test of the published prediction. The general growth law counts once.

**P3a ranks 23rd.** The [project’s priority notes](../projects/sarkozy-sos-problem-7-1/PRIORITY.md) distinguish the higher-arity necessity and constant spectrum from earlier binary and digit constructions. The [Li–Ma abstract](https://arxiv.org/abs/1108.5832) requires a positive prime power dividing the smallest weight. This cannot apply directly to a list containing 1. The onset algorithm remains part of the proof record and carries no separate weight here. This comparison does not establish priority.

## Continuity with earlier proposals

The literature check revises the first 26 places. W36.3 now appears as supporting work. For the 353 contributions after the first 97, proposal 02 supplies a starting order. The revision compares the scope of the claims, the improvement over cited work and the parts still open. Original ties generally stay together when the comparison gives no reason to split them. We give each new contribution its own place or a small shared rank. These are editorial estimates based on the statements and scope notes.

The combined list has 289 distinct ranks. Of those, 186 belong to a single entry, 61 to pairs, 28 to triples, 12 to groups of four and 2 to groups of five. The research-only list has 158 distinct ranks, with no more than 3 entries per rank. Both lists use competition numbering and allow at most six entries at one position. Historical comparison columns reproduce their sources.

## Examples of decisions within tiers

| Tier | Combined rank | Reason |
|---|---|---|
| T5 | 98, 99 | R049 preserves the optimal discrepancy constant at every fixed correlation order. R051 gives an exact large-cycle Ramsey formula over a range of rim lengths. It shares 99 with W9.6, which gives a sharp leading threshold in a constrained three-color problem. |
| T5 | 103, 104 | R093 determines the leading coefficient with bounded error for every fixed subset size. W32.3 gets separate credit for triples, including exact values at multiples of 13. The gain in breadth puts R093 just ahead. |
| T6 | 191, 196 | The exact inducibility, spiral classification and all-level spectrum results lead the former five-way tie. The Wilf result and P1d require additional restrictions on density or geometry. |
| T7 | 255, 256 | P14e extends the residue analysis to growing moduli. P14d weakens the density assumption for fixed rings. I give the broader modulus range a small edge. |
| T8 | 273, 274 | R173 gives arbitrary precision and exact termination above two. R171 improves both bounds on the covering constant, leaving its value open. |
| T9 | 302, 309 | R175 obtains the order of the local folded-cube parameter in both parities. R178 includes list and linear variants, but its improvement for Green 74 applies only in dimensions 5, 6 and 8. |
| T10 | 364 | R184 extends the three-point result to reduced gap four. The scope of this extra case puts it at the end of the tier. |
| T12 | 398, 401 | W14.7 supplies a sharp subgroup bound and classification. For W20.4, credit is limited to positive real specializations after the earlier ordinary and bivariate result. |
| T13 | 426, 428 | The six retained entries at main rank 241 split into two graph optimization results and four enumeration results. The exact extremal values and classifications lead the recurrences and asymptotic refinements. |
| T14 | 450 | W41.7 remains at the end because the cited paper already proves the hardness theorem by the same method. Its role here is verification. |

The band guarantee applies to the 262 retained original rows. The ten original flagships were compared individually, and the remaining 252 keep their old bands. The [literature assessment](../review/PRIOR-WORK.md#leading-results-and-related-work) covers 41 additions and W3.7. Eighteen precede W3.7, compared with fifteen in proposal 02. This counts contributions. A comparison that adds each draft separately to the old list answers a different question.

**How much of the old disagreement was counting?** Grouping chapters by catalog ID reduces the earlier comparison above W3.7 from 42 versus 15 rows to 18 versus 12 records. The current 18 rows ahead of W3.7 represent 14 records. Catalog IDs give a reproducible proxy for breadth, although one project can cover several independent questions.

The model tally and earlier proposal column have moved off the reading page. The source and history fields remain in the data. A dash in the ✓ column means no novelty assessment is linked. The old main ranks are shown separately, including ties. No proof, review verdict or formalization status changed.

## Leading contributions

The two numeric columns compare proposal 02 with the current combined ranking. These are impact estimates conditional on the claims surviving review.

| ID | Contribution | 02 | Current | Reason |
|---|---|---|---|---|
| R052 | [Valtr’s large-hole conjecture in even dimensions](../results/discrete-geometry-and-tilings/r052-large-holes-in-even-dimensions/PROOF.md) | 7 | 4 | The remaining even dimensions would complete Valtr’s 2002 conjecture. The bound on points in each simplex is part of the original question. |
| P4a | [A power-saving asymptotic for one-sided fractional Brownian survival](../projects/fractional-brownian-persistence-and-conditioning/p4a-one-sided-survival.md) | 2 | 9 | Molchan established the exponent. Mönch had the equivalent below H = 1/2. The new equivalent above 1/2 and relative power saving across the range earn this place on their own. |
| P7a | [The Erdős–Rothschild book problem with a linear edge deficit](../projects/extremal-booksize/p7a-linear-deficit.md) | 9 | 15 | Determines the whole linear-deficit function with a square-root correction and bounded error for fixed c. Other deficit scales receive separate credit. |
| R042 | [Higher-order terms for extra cube vertices in random spans](../partials/r042-extra-cube-vertices-in-random-spans/PROOF.md) | 14 | 17 | Extends the earlier leading-term estimates with higher terms and reaches codimension two for extra vertices. The rectangular expansion extends Xie’s leading term. The hyperplane case for extra vertices remains open here. |
| R031 | [A leading constant for Gaussian Kac polynomials with no real roots](../self-posed/r031-finite-gaussian-kac-polynomials/PROOF.md) | 21 | 18 | Gives a prefactor for finite Gaussian polynomials with quantitative variance hypotheses, plus a stationary prefactor theorem. The logarithmic exponent was known. |
| W3.7 | [Every period sequence is realized by a convex rational polytope](../results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md) | 16 | 19 | Resolves the period-sequence question for convex rational polytopes. He also stated the theorem using another construction. The grafting method is reused in R001. |
| R001 | [Prescribing Ehrhart coefficient fluctuations and face indices together](../self-posed/r001-ehrhart-coefficient-fluctuations/PROOF.md) | 43 | 22 | Beyond the periods in W3.7, classifies admissible fluctuations up to common scaling with prescribed face indices and optional central symmetry. The polynomial part and least scale remain open. |
| P3a | [Sárközy–Sós 7.1 on constant weighted representation counts](../projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) | 18 | 23 | The main advance is necessity for positive weights in higher arity, together with the attainable constants. Binary existence and much of the digit construction have precedents. |
| P6c | [Fishburn–Trotter extremizers for linear counts above 2n − 3](../projects/linear-extensions-and-order-polytopes/p6c-fishburn-trotter.md) | 28 | 26 | Fishburn (1999) covers up to $2n-3$ comparable pairs. The proposed eventual classification goes beyond that cutoff for slopes above two and for slope two with offset at least $-2$. |
| P5b | [Three continuous walks contradict Mendonça’s subsequence prediction](../projects/monotone-subsequences-of-walks/p5b-continuous-increments.md) | 20 | 27 | The fine-bin argument refutes Mendonça’s prediction for three continuous laws. P5a already uses that argument, so the sharp general law receives credit only there. |
| P12a | [Pairing roots and critical points of Weyl and random matrix polynomials](../projects/random-polynomial-critical-points/p12a-root-pairing.md) | 44 | 30 | Covers Weyl and random-matrix cases of Kabluchko–Seidel 4.1 under stated hypotheses and adds Weyl fluctuations. Independent roots have prior work. |
| P12b | [Non-Gaussian fluctuations of complex Ginibre critical points](../projects/random-polynomial-critical-points/p12b-ginibre-fluctuations.md) | 32 | 31 | The fourth-power tail overturns a numerical prediction for Ginibre matrices following Conjecture 4.2. The numbered conjecture concerns independent roots. |
| R106 | [Sharp asymptotics for the number of distinct period sets of words](../results/enumerative-combinatorics/r106-period-sets-of-words/PROOF.md) | 64 | 42 | A relative asymptotic for the Guibas–Odlyzko counts captures periodic fluctuations and yields limit laws. |
| P14a | [The residue law for perfect matching counts in random hypergraphs](../projects/random-matching-counts-modulo-integers/p14a-matching-residues.md) | 61 | 49 | For matching counts the residue law reaches every fixed modulus in uniformity at least three, and odd moduli for graphs under the stated character gap. |
| W10.3 | [The permanent of a random bipartite graph is uniform modulo 3](../results/algebra-and-coding/wave-10-3-random-bipartite-permanent-mod-3/PROOF.md) | 25 | 50 | The permanent law covers independent nonuniform entries modulo each fixed odd prime. Sun–Yang–Zeng already had the uniform-entry case. |
| R045 | [Balanced repetitions minimize the sum of absolute inner products](../results/analysis-probability-and-optimization/r045-balanced-repetitions-and-frame-energies/PROOF.md) | 27 | 51 | Covers the frame problem in 5.2 and gives the order of the transition gap in 5.1. The proposed universal location remains open. |
| W50.8 | [Uniform cycle asymptotics over all nontrivial descent sets](../results/enumerative-combinatorics/wave-50-8-elizalde-troyka-uniform-cycle-descents/PROOF.md) | 31 | 53 | The worst-case error over all nontrivial descent sets is sharp, including an exact value for large odd sizes. |
| W41.4 | [The 213-to-123 rewrite on Young-diagram transversals is confluent](../results/enumerative-combinatorics/wave-41-4-stankova-213-123-confluence/PROOF.md) | 38 | 53 | Settles Stankova’s confluence conjecture for Young diagrams through a finite analysis of local forks. |
| R046 | [A Poisson law for missing primes of central binomial coefficients](../results/number-theory-and-additive/r046-missing-primes-of-central-binomial-coefficients/PROOF.md) | 41 | 77 | Li established the earlier scale result. Credit here is for a phase-dependent Poisson law, the least-nondivisor distribution and typical short intervals. |

**R033 stays at 4 on the self-posed shelf.** The [source notes](../self-posed/r033-real-root-avoidance-with-iid-coefficients/PRIOR.md) credit the earlier exponent work and the Poonen–Stoll application. They describe the positive prefactor as a strengthening under a logarithmic moment assumption. The cited exponent prediction allows a subpower error and a wider class of laws. It does not specify the finite positive limit. I would move this row if a source directly poses the prefactor question. Its shelf records the origin of the question and carries no impact penalty.

**Scope of the comparison.** The independent estimates in [fable.tsv](fable.tsv) rank the 188 additions only. The original estimates against main consider one insertion at a time. This revision uses the later critique of the combined list for selected judgments. It does not attribute a combined ranking to the reviewer.
