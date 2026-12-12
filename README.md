# kiwi-math-slopdrop

A curated, carefully pruned public release of AI-assisted proposed proofs, counterexamples, bijections, and partial theorems — primarily in discrete mathematics, enumerative combinatorics, discrete geometry, and adjacent areas.

Maintained by **Adrián Vázquez** ([`@aadrianvv`](https://github.com/aadrianvv)).

> [!IMPORTANT]
> **Read this before treating anything here as an established theorem:**
> - These are **proposed proofs**, not peer-reviewed publications. Lean 4 checks are available for selected results; most entries are **not yet formally verified**. See the [exact Lean coverage and replay guide](formalization/SCOPES.md).
> - **A deep review has covered every ranked result once**, in parallel with the Lean campaign: each result was checked for whether the stated theorem is the one the source asks for and the one the proof (or its Lean formalization) establishes, for its prior-work credit against the literature, and for its reproducibility, with a read of the mathematics whose depth depends on how much Lean already covers. It mostly confirmed the mathematics and corrected prior-work credit and citations; it also removed entries whose results were already known, narrowed several claims, found one formula false and left two proposed proofs marked as open. [Review status](#review-status) has the verdicts. AI review certifies neither human peer review nor mathematical priority.
> - Across **244 public entries** (3 multi-theorem projects and 241 standalone results), subtle gaps or edge-case slips may still exist. **Counterexamples, gap reports, prior-art references, and Lean 4 formalization PRs are very welcome.**

---

## Why this repository exists & how it was built

I started running experiments to test new AI models' capabilities on open mathematical problems — primarily developing and internally refereeing proofs with **GPT-6.2** agents through my personal **Dot** since its release in Europe — and the collection simply grew too large and interesting not to share publicly in case parts of it help move mathematics forward. I first tried researching a few difficult problems in depth, which became the three multi-theorem projects, and afterwards launched a campaign that optimized for breadth, which produced the standalone results.

Rigorous pruning, prior-art/scope triage, and repository organization and documentation were performed with **Gemini 4 Neon** (backed by dedicated literature and hold-resolution reviews), followed by strict multi-pass pre-release scrutiny by a **Dot (GPT-6.2)** agent (mathematical correctness and live replay verification across all 3 projects and the 134 standalone entries then on the main shelf) to verify the correctness and integrity of the repository. Earlier work I contributed under `@aadrianvv` to Cinna Davis's [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures) is **not** copied or double-counted in this repository.

---

## Release Overview

<!-- generated:overview:begin -->
<table>
<thead>
<tr><th rowspan="2" align="left">Collection</th><th rowspan="2" align="left">Folder / file</th><th rowspan="2">Entries</th><th colspan="4">Lean status</th></tr>
<tr><th>⬜</th><th>🟡</th><th>🟢</th><th>✅</th></tr>
</thead>
<tbody>
<tr><td><b>Deep multi-theorem projects</b></td><td><a href="projects/README.md"><code>projects/</code></a></td><td align="right"><b>3</b></td><td align="right">3</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><b>Results on externally posed problems</b> <i>(7 field folders)</i></td><td><a href="results/README.md"><code>results/</code></a></td><td align="right"><b>152</b></td><td align="right">90</td><td align="right">19</td><td align="right">5</td><td align="right">38</td></tr>
<tr><td><b>Requested proofs, bijections and algorithms</b></td><td><a href="bijections-and-methods/README.md"><code>bijections-and-methods/</code></a></td><td align="right"><b>16</b></td><td align="right">16</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><b>Partial theorems</b></td><td><a href="partials/README.md"><code>partials/</code></a></td><td align="right"><b>42</b></td><td align="right">38</td><td align="right">1</td><td align="right">0</td><td align="right">3</td></tr>
<tr><td><b>Self-posed follow-ups</b></td><td><a href="self-posed/README.md"><code>self-posed/</code></a></td><td align="right"><b>31</b></td><td align="right">28</td><td align="right">0</td><td align="right">0</td><td align="right">3</td></tr>
<tr><td><b>All public entries</b></td><td><a href="catalog.tsv"><code>catalog.tsv</code></a></td><td align="right"><b>3 projects + 241 standalone</b></td><td align="right">175</td><td align="right">20</td><td align="right">5</td><td align="right">44</td></tr>
<tr><td><b>Withheld Q4-2026 preprints</b> <i>(SHA-256 hash only)</i></td><td><a href="WITHHELD-Q4-2026.md"><code>WITHHELD-Q4-2026.md</code></a></td><td align="right"><b>12 <i>(withheld)</i></b></td><td align="right">–</td><td align="right">–</td><td align="right">–</td><td align="right">–</td></tr>
</tbody>
</table>
<!-- generated:overview:end -->

**Lean status by rank band.** This table counts the 266 ranked contributions, including the 25 groups from the three projects. It reflects whole-entry badges, not the number of individual clauses checked.

<!-- generated:rank-bands:begin -->
<table>
<thead>
<tr><th rowspan="2" align="left">Rank band</th><th rowspan="2">Contributions</th><th colspan="4">Lean status</th></tr>
<tr><th>⬜</th><th>🟡</th><th>🟢</th><th>✅</th></tr>
</thead>
<tbody>
<tr><td><a href="RANKING.md#band-1">1. Flagships</a></td><td align="right"><b>10</b></td><td align="right">0</td><td align="right">2</td><td align="right">0</td><td align="right">8</td></tr>
<tr><td><a href="RANKING.md#band-2">2. Major advances</a></td><td align="right"><b>28</b></td><td align="right">8</td><td align="right">3</td><td align="right">0</td><td align="right">17</td></tr>
<tr><td><a href="RANKING.md#band-3">3. Strong general results</a></td><td align="right"><b>40</b></td><td align="right">20</td><td align="right">2</td><td align="right">2</td><td align="right">16</td></tr>
<tr><td><a href="RANKING.md#band-4">4. Strong scoped advances</a></td><td align="right"><b>21</b></td><td align="right">12</td><td align="right">6</td><td align="right">1</td><td align="right">2</td></tr>
<tr><td><a href="RANKING.md#band-5">5. Strong specialized results</a></td><td align="right"><b>22</b></td><td align="right">21</td><td align="right">0</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="RANKING.md#band-6">6. Substantial contributions</a></td><td align="right"><b>39</b></td><td align="right">34</td><td align="right">2</td><td align="right">1</td><td align="right">2</td></tr>
<tr><td><a href="RANKING.md#band-7">7. Solid scoped contributions</a></td><td align="right"><b>20</b></td><td align="right">15</td><td align="right">4</td><td align="right">1</td><td align="right">0</td></tr>
<tr><td><a href="RANKING.md#band-8">8. Specialized completions and partials</a></td><td align="right"><b>25</b></td><td align="right">22</td><td align="right">2</td><td align="right">0</td><td align="right">1</td></tr>
<tr><td><a href="RANKING.md#band-9">9. Focused refinements</a></td><td align="right"><b>28</b></td><td align="right">27</td><td align="right">1</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><a href="RANKING.md#band-10">10. Narrow exact results</a></td><td align="right"><b>15</b></td><td align="right">15</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><a href="RANKING.md#band-11">11. Companions and limited advances</a></td><td align="right"><b>18</b></td><td align="right">18</td><td align="right">0</td><td align="right">0</td><td align="right">0</td></tr>
<tr><td><b>All ranked contributions</b></td><td align="right"><b>266</b></td><td align="right">192</td><td align="right">22</td><td align="right">5</td><td align="right">47</td></tr>
</tbody>
</table>
<!-- generated:rank-bands:end -->

**Status labels.** Every entry carries one label, shown in the **St.** column below.

- `⬜` written proof, no bundled code
- `⚙️` written proof with bundled checks that the proof does not depend on
- `🖥️` computer-assisted: at least one proof step rests on a bundled computation or certificate
- `🟡` partial Lean 4 formalization · `🟢` partial Lean 4 plus computer checks complete the argument · `✅` the ranked claim is fully verified in Lean 4

The first three all mean that Lean formalization has not started; both tables above count them under `⬜`. **Rev.** is the review mark: ✓ reviewed in the verification campaign, – not yet reviewed; it links to the evidence report. After the mark, 🔧 means a proof step needed a mathematical repair, ✂️ that the statement was narrowed, ⚠️ that a gap is open and ❌ that the claim was refuted. In the **ID** column, `W` stands for Wave, `A·` for Audit and `P` for a project contribution group. Lean badges describe the whole ranked row. A 🟡 row can contain a complete Lean answer to the original question if the row also includes a broader claim that is not formalized. See the [scope register](formalization/SCOPES.md) for what each file proves. The basis for `⚙️` versus `🖥️` is in [`review/computation-roles.tsv`](review/computation-roles.tsv).

### All results by rank

One line per ranked contribution: 241 standalone entries and 25 contribution groups from the three projects. Sources, scope and prior-work credit for each are in [`RANKING.md`](RANKING.md); bands carry more weight than small differences in rank.

<!-- generated:ranking:begin -->
| Result | ID | St. | Rev. |
|---|---|:---:|:---:|
| **Band 1 · Flagships** (10) | | | |
| **1.** [Every period sequence is realized by a convex rational polytope](results/discrete-geometry-and-tilings/wave-3-7-ehrhart-all-convex-period-sequences/PROOF.md) | W3.7 | ✅ | [✓](review/reports/wave-3-7.md) |
| **2.** [The permanent of a random bipartite graph is uniform modulo 3](results/algebra-and-coding/wave-10-3-random-bipartite-permanent-mod-3/PROOF.md) | W10.3 | ✅ | [✓](review/reports/wave-10-3.md) |
| **2.** [The 213-to-123 rewrite on Young-diagram transversals is confluent](results/enumerative-combinatorics/wave-41-4-stankova-213-123-confluence/PROOF.md) | W41.4 | ✅ | [✓](review/reports/wave-41-4.md) |
| **2.** [Uniform cycle asymptotics over all nontrivial descent sets](results/enumerative-combinatorics/wave-50-8-elizalde-troyka-uniform-cycle-descents/PROOF.md) | W50.8 | ✅ | [✓](review/reports/wave-50-8.md) |
| **5.** [Prime-group colorful partition theorem](projects/colorful-convex-partitions/02-prime-groups.md) | P1a | 🟡 | [✓](review/reports/p1a.md) |
| **5.** [Sárközy–Sós Problem 7.1: when positive weights give constant representation counts](projects/sarkozy-sos-problem-7-1/weighted-representations-all-lengths.md) | P3a | 🟡 | [✓](review/reports/p3a.md) |
| **7.** [Speyer’s quadratic coefficient in every rank](projects/speyer-g-polynomial-and-panzer-n2/proofs/quadratic.md) | P2a | ✅ | [✓](review/reports/p2a.md) |
| **8.** [Transcendence of the limiting probability of an unbordered word](results/enumerative-combinatorics/wave-44-5-unbordered-word-limit-transcendence/PROOF.md) | W44.5 | ✅ | [✓](review/reports/wave-44-5.md) |
| **9.** [The local Ehrhart polynomial of a lattice polytope of large width](results/discrete-geometry-and-tilings/wave-1-1-nill-local-ehrhart-proof/PROOF.md) | W1.1 | ✅ | [✓](review/reports/wave-1-1.md) |
| **9.** [The permutohedron is the unique optimal Hilbert embedding of its graph metric](results/discrete-geometry-and-tilings/wave-36-5-permutohedron-optimal-euclidean-distortion/PROOF.md) | W36.5 | ✅ | [✓](review/reports/wave-36-5.md) |
| **Band 2 · Major advances** (28) | | | |
| **11.** [The odd-cycle Ramsey number with at most two colour changes](results/graphs-and-algorithms/wave-9-6-odd-few-color-cycle-full-proof/PROOF.md) | W9.6 | ✅ | [✓](review/reports/wave-9-6.md) |
| **12.** [The metric dimension of the Johnson graph on triples: the sharp coefficient 8/13](results/graphs-and-algorithms/wave-32-3-drera-spiga-johnson-triples/PROOF.md) | W32.3 | ✅ | [✓](review/reports/wave-32-3.md) |
| **12.** [The smallest possible first value of a random longest increasing subsequence](results/enumerative-combinatorics/wave-36-4-lis-first-value-limit/PROOF.md) | W36.4 | 🟡 | [✓ 🔧](review/reports/wave-36-4.md) |
| **14.** [The interval Schur conjecture fails at four colors](results/number-theory-and-additive/wave-51-7-aragao-chapman-ortega-souza-interval-schur/PROOF.md) | W51.7 | ✅ | [✓](review/reports/wave-51-7.md) |
| **15.** [Every sumset-intersection spectrum containing 1 occurs in the integers](results/number-theory-and-additive/wave-55-6-arbitrary-sumset-intersection-spectra-in-z/PROOF.md) | W55.6 | ✅ | [✓](review/reports/wave-55-6.md) |
| **16.** [The Novik–Zheng Λ spheres are nonpolytopal beyond the initial cross-polytope](results/posets-and-topology/wave-14-4-lambda-sphere-nonpolytopality/PROOF.md) | W14.4 | ✅ | [✓](review/reports/wave-14-4.md) |
| **17.** [Equality of binary linear-code weight enumerators is C_=P-complete](results/algebra-and-coding/wave-41-8-binary-weight-enumerator-equality/PROOF.md) | W41.8 | 🟡 | [✓](review/reports/wave-41-8.md) |
| **17.** [A negative answer to Elizalde–Noy Question 7.2](results/enumerative-combinatorics/wave-5-6-consecutive-avoidance-not-entire/PROOF.md) | W5.6 | ✅ | [✓](review/reports/wave-5-6.md) |
| **17.** [Exact minimum degree-6 monomial cover for all n (Merino et al. Conj. 5.6)](results/discrete-geometry-and-tilings/audit-2-3-sextic-minimum-monomial-covers/PROOF.md) | A·2.3 | ✅ | [✓](review/reports/audit-2-3.md) |
| **20.** [Speyer’s nominal penultimate coefficient in every rank](projects/speyer-g-polynomial-and-panzer-n2/proofs/penultimate.md) | P2b | ✅ | [✓](review/reports/p2b.md) |
| **21.** [Exact iff onset for monic p-adic polynomial root-count stabilization (MO 515610 Q2)](results/algebra-and-coding/audit-a3-monic-padic-root-stabilization/PROOF.md) | A·A3 | ✅ | [✓](review/reports/audit-a3.md) |
| **21.** [The zero-radius forest theorem and an exact singleton law](results/analysis-probability-and-optimization/wave-51-2-berzunza-ojeda-janson-zero-radius-forests/PROOF.md) | W51.2 | ✅ | [✓](review/reports/wave-51-2.md) |
| **23.** [A diameter bound for multicolored Sperner simplices](results/posets-and-topology/wave-4-5-sperner-multicolor-proof/PROOF.md) | W4.5 | ✅ | [✓](review/reports/wave-4-5.md) |
| **23.** [No constant number of disjoint convex curves suffices for planar drawings](results/discrete-geometry-and-tilings/wave-15-7-disjoint-convex-curve-support/PROOF.md) | W15.7 | ⚙️ | [✓](review/reports/wave-15-7.md) |
| **23.** [A modular obstruction, a torus counterexample, and the high-dimensional density limit](results/discrete-geometry-and-tilings/wave-20-8-monochromatic-grid-density-conjectures/PROOF.md) | W20.8 | 🟡 | [✓](review/reports/wave-20-8.md) |
| **26.** [Simultaneous all-index sharp Ehrhart lower bound for large dimensions (Tsuchiya Conj. 2.6)](partials/audit-b10-tsuchiya-ehrhart-simultaneous-asymptotic/PROOF.md) | A·B10 | ⚙️ | [✓](review/reports/audit-b10.md) |
| **26.** [Strict unimodality of labelled triangle-free graph counts for sufficiently large n (MO 435881)](partials/audit-a6-triangle-free-eventual-unimodality/PROOF.md) | A·A6 | ⚙️ | [✓ 🔧](review/reports/audit-a6.md) |
| **26.** [The five-point quantitative lattice Helly number in every dimension](partials/wave-2-6-helly-five-all-dimensions/PROOF.md) | W2.6 | ✅ | [✓](review/reports/wave-2-6.md) |
| **26.** [Zero-total forms: existence criterion and sharp divisor](projects/sarkozy-sos-problem-7-1/01-ordered-total-zero.md) | P3b | ⚙️ | [✓](review/reports/p3b.md) |
| **30.** [The exact C₄-free extremal number on 70 vertices is 301](results/graphs-and-algorithms/wave-39-8-c4-free-extremal-70-vertices/PROOF.md) | W39.8 | ✅ | [✓](review/reports/wave-39-8.md) |
| **31.** [Exact invariant triangulation denominator for two regular simplexes](results/discrete-geometry-and-tilings/wave-19-1-product-simplex-exact-triangulation-denominator/PROOF.md) | W19.1 | ✅ | [✓](review/reports/wave-19-1.md) |
| **31.** [Every exposed red cherry is optimal](results/graphs-and-algorithms/wave-54-6-convex-grabbing-greedy/PROOF.md) | W54.6 | ✅ | [✓](review/reports/wave-54-6.md) |
| **33.** [The exact monochromatic four-cycle packing minimum at even projective-plane orders](partials/wave-7-1-monochromatic-c4-exact-even-plane-orders/PROOF.md) | W7.1 | ⚙️ | [✓](review/reports/wave-7-1.md) |
| **33.** [Exact quadratic Steiner sparsifiers at bounded treewidth](partials/wave-5-7-steiner-sparsifiers-bounded-treewidth/PROOF.md) | W5.7 | ✅ | [✓](review/reports/wave-5-7.md) |
| **35.** [Exact law for the number of patterns in a random permutation](results/enumerative-combinatorics/wave-24-3-random-permutation-pattern-law/PROOF.md) | W24.3 | ⚙️ | [✓](review/reports/wave-24-3.md) |
| **36.** [The PSD zero forcing number of a Steiner triple system incidence graph](results/graphs-and-algorithms/wave-32-6-deaett-hall-steiner-psd-zero-forcing/PROOF.md) | W32.6 | ✅ | [✓](review/reports/wave-32-6.md) |
| **36.** [Composite group counts in three dimensions](projects/colorful-convex-partitions/README.md#theorem-register) | P1b | 🖥️ | [✓](review/reports/p1b.md) |
| **36.** [Signed lists of lengths two through four](projects/sarkozy-sos-problem-7-1/mixed-sign-arity-four.md) | P3c | ⚙️ | [✓](review/reports/p3c.md) |
| **Band 3 · Strong general results** (40) | | | |
| **39.** [Every K2,3-free graph with a medico vertex is a partial cube](results/graphs-and-algorithms/wave-27-8-k-median-partial-cube-embedding/PROOF.md) | W27.8 | ✅ | [✓](review/reports/wave-27-8.md) |
| **39.** [The complete triplet classification for random ordered hypermatchings](results/graphs-and-algorithms/wave-51-6-dudek-grytczuk-przybylo-rucinski-nonharmonious-triples/PROOF.md) | W51.6 | ⬜ | [✓](review/reports/wave-51-6.md) |
| **41.** [Negative coefficients for all m > 4 in Andrews–El Bachraoui Open Problem 1](results/number-theory-and-additive/audit-1-1-andrews-el-bachraoui-open-problem-1/PROOF.md) | A·1.1 | 🟢 | [✓](review/reports/audit-1-1.md) |
| **42.** [Sharp minimum clumsy-packing density over connected mixed palettes at fixed area](results/discrete-geometry-and-tilings/audit-a4-connected-clumsy-palette-density/PROOF.md) | A·A4 | ✅ | [✓](review/reports/audit-a4.md) |
| **42.** [The Manin matrix variety is neither irreducible, normal, nor Cohen–Macaulay](results/algebra-and-coding/wave-36-1-manin-variety-two-components/PROOF.md) | W36.1 | ⚙️ | [✓](review/reports/wave-36-1.md) |
| **44.** [Escape from singularity in the incremental random-matrix walk](results/analysis-probability-and-optimization/wave-42-2-random-matrix-walk-singularity/PROOF.md) | W42.2 | ⚙️ | [✓](review/reports/wave-42-2.md) |
| **44.** [A counterexample family to the normalized curvature–diameter conjecture](results/graphs-and-algorithms/wave-2-5-curvature-counterexample-hypercube-blowups/PROOF.md) | W2.5 | ✅ | [✓](review/reports/wave-2-5.md) |
| **44.** [Refutation of unweighted determinant-minor Sperner property (MO 288872 Q2)](results/posets-and-topology/audit-d7-determinant-sperner-mo288872/PROOF.md) | A·D7 | ✅ | [✓](review/reports/audit-d7.md) |
| **47.** [A sphere whose canonical 2-stacked filling is not a topological ball](results/posets-and-topology/wave-3-8-stacked-filling-double-suspension-counterexample/PROOF.md) | W3.8 | ⬜ | [✓](review/reports/wave-3-8.md) |
| **47.** [Exact positions of the unique Erdős–Szekeres subsequence](results/enumerative-combinatorics/wave-45-3-unique-erdos-szekeres-positions/PROOF.md) | W45.3 | ✅ | [✓](review/reports/wave-45-3.md) |
| **47.** [The binomial-basis coefficients of nested binomials are log-concave](results/enumerative-combinatorics/wave-59-2-nested-binomial-log-concavity/PROOF.md) | W59.2 | ✅ | [✓](review/reports/wave-59-2.md) |
| **50.** [The unrestricted inducibility of Q4 is 1/2](results/graphs-and-algorithms/wave-4-3-q4-unrestricted-inducibility/PROOF.md) | W4.3 | ✅ | [✓](review/reports/wave-4-3.md) |
| **50.** [The escaping local limits of every Fermat spiral](results/discrete-geometry-and-tilings/wave-14-2-fermat-spiral-chabauty-limits/PROOF.md) | W14.2 | ⚙️ | [✓](review/reports/wave-14-2.md) |
| **50.** [Simple adjacency spectrum of Feigenbaum graphs at all levels n >= 2](results/graphs-and-algorithms/audit-2-5-feigenbaum-simple-spectrum/PROOF.md) | A·2.5 | ✅ | [✓](review/reports/audit-2-5.md) |
| **50.** [Arithmetic-free quartic threshold for Wilf (draft)](partials/wave-1-5-wilf-quartic-bound-draft/PROOF.md) | W1.5 | ⬜ | [✓](review/reports/wave-1-5.md) |
| **50.** [Clustered-majority theorem](projects/colorful-convex-partitions/01-clustered-majority.md) | P1d | ⚙️ | [✓](review/reports/p1d.md) |
| **55.** [The descent polynomial for (n−4)-stack-sortable permutations is real-rooted](results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/PROOF.md) | W56.7 | ✅ | [✓](review/reports/wave-56-7.md) |
| **56.** [Two asymptotic regimes for Stanley’s alternating-block subsequences](results/analysis-probability-and-optimization/wave-60-7-mo210098-stanley-crossover/PROOF.md) | W60.7 | ⚙️ | [✓](review/reports/wave-60-7.md) |
| **57.** [No uniform single-direction recurrence for the LIS array](results/enumerative-combinatorics/wave-53-7-lis-bivariate-nonholonomic/PROOF.md) | W53.7 | ⬜ | [✓](review/reports/wave-53-7.md) |
| **57.** [Sharp constant 81215/144144 for distinct closed-neighborhood maxima (MO 150906 follow-up)](self-posed/audit-c3-closed-neighborhood-maxima-sharp-constant/PROOF.md) | A·C3 | ✅ | [✓](review/reports/audit-c3.md) |
| **59.** [The sharp worst-case norm of a compressed random permutation](results/analysis-probability-and-optimization/wave-42-6-random-permutation-compression/PROOF.md) | W42.6 | ✅ | [✓](review/reports/wave-42-6.md) |
| **59.** [A uniform additive constant in online component stopping on trees](results/graphs-and-algorithms/wave-32-7-lason-online-tree-components-constant/PROOF.md) | W32.7 | ⬜ | [✓](review/reports/wave-32-7.md) |
| **59.** [Log-free Omega(H^(3/2)) lower and O(H^2) upper bounds on sumset-race diameter](partials/audit-b8-sumset-race-diameter-bounds/PROOF.md) | A·B8 | ⬜ | [✓](review/reports/audit-b8.md) |
| **59.** [Low-rank Speyer positivity through five; cubic through six](projects/speyer-g-polynomial-and-panzer-n2/proofs/low-rank.md) | P2c | ✅ | [✓](review/reports/p2c.md) |
| **63.** [The Feigenbaum empirical spectral distribution has a continuous limit](results/graphs-and-algorithms/wave-11-f-feigenbaum-spectral-limit/PROOF.md) | W11.F | ✅ | [✓](review/reports/wave-11-f.md) |
| **63.** [The leading logarithm of the number of minimally strong digraphs](partials/wave-46-8-minimally-strong-digraph-log-asymptotics/PROOF.md) | W46.8 | ⚙️ | [✓](review/reports/wave-46-8.md) |
| **63.** [First-cut obstructions for colorful convex partitions](projects/colorful-convex-partitions/06-three-group-obstruction-and-dimension-lift.md) | P1c | 🖥️ | [✓](review/reports/p1c.md) |
| **66.** [Exact planar specialty for every exceptional edge count](results/graphs-and-algorithms/wave-45-5-planar-specialty-question-24/PROOF.md) | W45.5 | 🟢 | [✓](review/reports/wave-45-5.md) |
| **67.** [Avoiding abstract squares with planar constraint graphs](results/enumerative-combinatorics/wave-51-3-grytczuk-pawlik-pleszczynski-planar-abstract-squares/PROOF.md) | W51.3 | ⚙️ | [✓](review/reports/wave-51-3.md) |
| **68.** [A classification and character formula for the anchored factorizations](results/algebra-and-coding/wave-60-6-mo228710-anchored-factorizations/PROOF.md) | W60.6 | 🟡 | [✓](review/reports/wave-60-6.md) |
| **68.** [Minimum spanning-tree leaf covers via separator coloring](results/graphs-and-algorithms/wave-45-8-spanning-tree-leaf-cover/PROOF.md) | W45.8 | ⚙️ | [✓](review/reports/wave-45-8.md) |
| **68.** [A criterion for all triples of prefix reversals](results/enumerative-combinatorics/wave-16-2-pancake-prefix-reversal-full-test/PROOF.md) | W16.2 | 🟡 | [✓](review/reports/wave-16-2.md) |
| **68.** [Exact-size translate packings: one third is the sharp universal constant for solvable groups](self-posed/wave-42-1-prescribed-size-solvable-group-tiling/PROOF.md) | W42.1 | ✅ | [✓](review/reports/wave-42-1.md) |
| **72.** [Mixed-sign existence criteria in arbitrary arity](projects/sarkozy-sos-problem-7-1/05-signed-families.md) | P3d | ⚙️ | [✓](review/reports/p3d.md) |
| **72.** [Panzer’s second invariant for three graph families](projects/speyer-g-polynomial-and-panzer-n2/proofs/panzer-n2.md) | P2d | 🖥️ | [✓](review/reports/p2d.md) |
| **72.** [Clone-block, terminal-block and ordinary-flat identities](projects/speyer-g-polynomial-and-panzer-n2/proofs/clone-recursion.md) | P2e | ⚙️ | [✓](review/reports/p2e.md) |
| **75.** [Fewest bases of coloopless paving matroids: the two-outside-point construction](self-posed/wave-49-1-coloopless-paving-extremal-bases/PROOF.md) | W49.1 | ✅ | [✓](review/reports/wave-49-1.md) |
| **76.** [Chu proof packet: precise combined scope](results/number-theory-and-additive/wave-2-1-chu-scope-audit/PROOF.md) | W2.1 | ⬜ | [✓](review/reports/wave-2-1.md) |
| **76.** [A uniform O(d log d) genus bound for deformed monotone Hurwitz interlacing](partials/wave-16-6-monotone-hurwitz-uniform-genus/PROOF.md) | W16.6 | ⚙️ | [✓](review/reports/wave-16-6.md) |
| **78.** [A nearly complete invertible bipartite graph whose permanent resists one edit](results/algebra-and-coding/wave-10-4-dense-permanent-one-edit-counterexample/PROOF.md) | W10.4 | ✅ | [✓](review/reports/wave-10-4.md) |
| **Band 4 · Strong scoped advances** (21) | | | |
| **79.** [A regular irreducible CIS graph need not be vertex-transitive](results/graphs-and-algorithms/wave-33-2-dobson-regular-cis-counterexample/PROOF.md) | W33.2 | 🟡 | [✓](review/reports/wave-33-2.md) |
| **80.** [The alternating-permutation embedding constant and its logarithmic correction](results/analysis-probability-and-optimization/wave-31-8-online-embedding-alternating-asymptotic/PROOF.md) | W31.8 | ⚙️ | [✓](review/reports/wave-31-8.md) |
| **80.** [Counting word-trees for arbitrary words](results/enumerative-combinatorics/wave-53-1-chapuy-word-trees/PROOF.md) | W53.1 | ✅ | [✓](review/reports/wave-53-1.md) |
| **82.** [A finite commutative medial magma with no large row matching](results/algebra-and-coding/wave-38-1-medial-magma-matching-counterexample/PROOF.md) | W38.1 | 🟡 | [✓](review/reports/wave-38-1.md) |
| **83.** [A single extra colour can increase recolouring diameter by a linear factor](results/graphs-and-algorithms/wave-33-7-cambie-unbounded-recolouring-jump/PROOF.md) | W33.7 | ⬜ | [✓](review/reports/wave-33-7.md) |
| **83.** [Almost every binary shuffle square has many roots](results/enumerative-combinatorics/wave-51-4-datko-pawlik-roots-of-binary-shuffle-squares/PROOF.md) | W51.4 | ⬜ | [✓](review/reports/wave-51-4.md) |
| **85.** [Finite Heisenberg growth polynomials in every dimension](results/algebra-and-coding/wave-36-6-finite-heisenberg-spherical-growth/PROOF.md) | W36.6 | ⚙️ | [✓](review/reports/wave-36-6.md) |
| **85.** [The exact sign of the rectangle-partition Wronskian](results/enumerative-combinatorics/wave-44-1-partition-wronskian-exact-sign/PROOF.md) | W44.1 | 🟡 | [✓](review/reports/wave-44-1.md) |
| **85.** [Exact enumeration for arbitrary simultaneous Dyck subsequence avoidance](results/enumerative-combinatorics/wave-55-8-multiple-dyck-subsequence-avoidance/PROOF.md) | W55.8 | ⚙️ | [✓](review/reports/wave-55-8.md) |
| **85.** [A uniform algebraic generating function at every finite pop-stack depth](partials/wave-13-4-all-finite-depth-pop-stack-gf/PROOF.md) | W13.4 | ✅ | [✓](review/reports/wave-13-4.md) |
| **89.** [Monotone path lengths on any product of simplices are log-concave](results/discrete-geometry-and-tilings/wave-55-1-product-simplex-log-concavity/PROOF.md) | W55.1 | ⬜ | [✓](review/reports/wave-55-1.md) |
| **90.** [Inverse theorem for restricted products in biordered groups](self-posed/wave-45-6-biordered-restricted-products/PROOF.md) | W45.6 | ⚙️ | [✓](review/reports/wave-45-6.md) |
| **90.** [An exponential saving for half-length cycles in cubic graphs](results/graphs-and-algorithms/wave-44-8-cubic-half-cycle-exponential-saving/PROOF.md) | W44.8 | ⚙️ | [✓](review/reports/wave-44-8.md) |
| **92.** [Polynomial-time exact probability of graphical IID degree tuples](self-posed/wave-43-8-weighted-graphical-degree-count/PROOF.md) | W43.8 | ⚙️ | [✓](review/reports/wave-43-8.md) |
| **93.** [The exact finite-grid Jensen stability constants](results/analysis-probability-and-optimization/wave-60-1-exact-jensen-stability-on-finite-grids/PROOF.md) | W60.1 | 🟡 | [✓](review/reports/wave-60-1.md) |
| **93.** [Palindromicity classification and root counterexamples for nested binomials](results/enumerative-combinatorics/wave-57-5-nested-binomial-polynomial-conjectures/PROOF.md) | W57.5 | 🟡 | [✓](review/reports/wave-57-5.md) |
| **95.** [The asymptotic clause of Caro–Lauri–Zarb Problem 7](results/graphs-and-algorithms/wave-9-2-degree-monotone-asymptotic-proof/PROOF.md) | W9.2 | ⬜ | [✓](review/reports/wave-9-2.md) |
| **96.** [Two-width Ferrers boards have dominant colorings, and all their color profiles are characterized](partials/wave-41-2-two-width-ferrers-all-color-profiles/PROOF.md) | W41.2 | ⚙️ | [✓](review/reports/wave-41-2.md) |
| **97.** [Exact chromatic number of every circulant containing an arithmetic pair of jumps](self-posed/wave-40-3-circulants-arithmetic-pair-chromatic/PROOF.md) | W40.3 | 🖥️ | [✓](review/reports/wave-40-3.md) |
| **98.** [The proposed 2n−4 distance-query optimum fails at six vertices](results/graphs-and-algorithms/wave-59-7-tree-diameter-distance-query-optimality-counterexample/PROOF.md) | W59.7 | 🟢 | [✓](review/reports/wave-59-7.md) |
| **99.** [Rank-two index coding over every fixed finite field](results/algebra-and-coding/wave-3-1-minrank-two-projective-line/PROOF.md) | W3.1 | 🟡 | [✓](review/reports/wave-3-1.md) |
| **Band 5 · Strong specialized results** (22) | | | |
| **100.** [High-rate Reed–Muller codes: the no-consecutive-ones count in every coset](partials/wave-46-2-reed-muller-runlength-high-rate/PROOF.md) | W46.2 | ⬜ | [✓](review/reports/wave-46-2.md) |
| **101.** [An involution-principle bijection for strong digraphs and cycles of tournaments](bijections-and-methods/wave-10-2-gessel-strong-digraph-cycle-bijection/PROOF.md) | W10.2 | ⚙️ | [✓](review/reports/wave-10-2.md) |
| **101.** [A growing number of missing sums under a matching deletion](results/number-theory-and-additive/wave-1-2-ouyang-logarithmic-missing-sums/PROOF.md) | W1.2 | ⬜ | [✓](review/reports/wave-1-2.md) |
| **101.** [Every real number is an attainable limiting derangement proportion](results/enumerative-combinatorics/wave-15-3-derangement-proportion-interval/PROOF.md) | W15.3 | ⚙️ | [✓](review/reports/wave-15-3.md) |
| **104.** [Disjoint positional additive factors of the integers](results/number-theory-and-additive/wave-36-8-disjoint-positional-additive-factors/PROOF.md) | W36.8 | ⚙️ | [✓](review/reports/wave-36-8.md) |
| **105.** [Mellit's ULU = NU: an elementary Bruhat-cell count](bijections-and-methods/wave-34-2-mellit-ulu-nu/PROOF.md) | W34.2 | ⬜ | [✓](review/reports/wave-34-2.md) |
| **105.** [The exact spectrum of smooth unit-edge lattice polygons](results/discrete-geometry-and-tilings/wave-47-3-smooth-unit-edge-polygon-spectrum/PROOF.md) | W47.3 | 🖥️ | [✓](review/reports/wave-47-3.md) |
| **105.** [Eventual unimodality for iterated pyramids](results/discrete-geometry-and-tilings/wave-55-2-iterated-pyramid-eventual-unimodality/PROOF.md) | W55.2 | ⬜ | [✓](review/reports/wave-55-2.md) |
| **105.** [Logarithmically many shattered parts can be necessary](results/posets-and-topology/wave-46-3-shattered-partition-log-lower-bound/PROOF.md) | W46.3 | ⬜ | [✓](review/reports/wave-46-3.md) |
| **105.** [The exact worst boundary-box ratio for order polytopes](results/posets-and-topology/wave-47-2-order-polytope-boundary-box-ratio/PROOF.md) | W47.2 | ⬜ | [✓](review/reports/wave-47-2.md) |
| **110.** [A simplex–matrix bijection for the classical parking-function polytope](bijections-and-methods/wave-7-4-parking-function-simplex-matrix-bijection/PROOF.md) | W7.4 | ⬜ | [✓](review/reports/wave-7-4.md) |
| **111.** [A joint signed Poisson approximation for fixed points and forbidden adjacencies](self-posed/wave-41-1-bounded-degree-adjacency-joint-law/PROOF.md) | W41.1 | ⬜ | [✓](review/reports/wave-41-1.md) |
| **112.** [Regular polygons in centered polygonal grids](results/discrete-geometry-and-tilings/wave-52-6-centered-n-gon-regular-subpolygons/PROOF.md) | W52.6 | ⬜ | [✓](review/reports/wave-52-6.md) |
| **113.** [Representative map spanning trees are NP-hard, even with triangular marked regions](results/graphs-and-algorithms/wave-15-6-representative-map-spanning-trees/PROOF.md) | W15.6 | ⬜ | [✓](review/reports/wave-15-6.md) |
| **114.** [Positive alternating prefixes are strongly NP-complete](results/graphs-and-algorithms/wave-43-2-positive-alternating-prefixes/PROOF.md) | W43.2 | ⚙️ | [✓](review/reports/wave-43-2.md) |
| **115.** [Generating totally balanced hypergraphs by reverse nest elimination](bijections-and-methods/wave-55-5-generating-totally-balanced-hypergraphs/PROOF.md) | W55.5 | ⚙️ | [✓](review/reports/wave-55-5.md) |
| **116.** [Convex subgraphs inherit a medico vertex](results/graphs-and-algorithms/wave-22-7-convex-subgraphs-of-kmedian-graphs/PROOF.md) | W22.7 | ✅ | [✓](review/reports/wave-22-7.md) |
| **117.** [Exact tree (t,r)-broadcast domination beyond path decompositions](results/graphs-and-algorithms/wave-33-3-tree-broadcast-domination-profiles/PROOF.md) | W33.3 | ⚙️ | [✓](review/reports/wave-33-3.md) |
| **117.** [Stock conditions, supercell rounding and bridge criteria](projects/colorful-convex-partitions/21-remainder-closure.md) | P1e | ⚙️ | [✓](review/reports/p1e.md) |
| **117.** [Positivity for structured short-circuit and cocircuit families](projects/speyer-g-polynomial-and-panzer-n2/structured-short-circuit/README.md) | P2f | ⚙️ | [✓ ✂️](review/reports/p2f.md) |
| **120.** [A connected (even bounded) poset with more negative Cartan eigenvalues](results/posets-and-topology/wave-37-1-cartan-inertia-negative-majority/PROOF.md) | W37.1 | 🖥️ | [✓](review/reports/wave-37-1.md) |
| **121.** [Quartic benchmark: bound 88 and structural exclusion](projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-loopless-88-and-eight-cycles.md) | P3e | ⚙️ | [✓](review/reports/p3e.md) |
| **Band 6 · Substantial contributions** (39) | | | |
| **122.** [Xu–Yan Problem 5.8 has a negative answer](results/algebra-and-coding/wave-50-3-xu-yan-t-eight-squares/PROOF.md) | W50.3 | 🟢 | [✓](review/reports/wave-50-3.md) |
| **122.** [The robust line-graph inequality fails, minimally at five vertices](results/graphs-and-algorithms/wave-51-5-bacso-patkos-tuza-vizer-robust-line-graph/PROOF.md) | W51.5 | 🟡 | [✓](review/reports/wave-51-5.md) |
| **124.** [Gaussian convex-hull intersection probabilities in dimensions two and three](partials/wave-59-6-planar-gaussian-radon-concavity/PROOF.md) | W59.6 | 🖥️ | [✓](review/reports/wave-59-6.md) |
| **124.** [Sublinear doubly resolving sets for folded hypercubes](partials/wave-16-8-folded-cube-doubly-resolving/PROOF.md) | W16.8 | ⚙️ | [✓](review/reports/wave-16-8.md) |
| **126.** [The sharp exponential rate of the two-path Manhattan determinant](partials/wave-43-6-manhattan-determinant-entropy/PROOF.md) | W43.6 | ⚙️ | [✓](review/reports/wave-43-6.md) |
| **126.** [The exact shortest length of a 4-permutation-avoiding word](results/enumerative-combinatorics/wave-42-5-four-permutation-avoiding-words/PROOF.md) | W42.5 | ⚙️ | [✓](review/reports/wave-42-5.md) |
| **126.** [A sublinear coloring with no two-by-two subgrid having both diagonals constant](partials/wave-46-5-grid-no-equal-diagonals/PROOF.md) | W46.5 | ⬜ | [✓](review/reports/wave-46-5.md) |
| **129.** [The proposed minimum-size graphs for joint position numbers are not extremal](results/graphs-and-algorithms/wave-41-3-sparse-general-monophonic-position/PROOF.md) | W41.3 | 🟡 | [✓](review/reports/wave-41-3.md) |
| **129.** [Exact planar line-cover numbers: dodecahedron 9, icosahedron 15](results/discrete-geometry-and-tilings/wave-58-3-platonic-line-cover-numbers/PROOF.md) | W58.3 | 🖥️ | [✓](review/reports/wave-58-3.md) |
| **129.** [Weighted fractional-part and nearest-integer sums: exact constants and parity](results/number-theory-and-additive/wave-37-3-weighted-fractional-and-nearest-sums/PROOF.md) | W37.3 | ⚙️ | [✓](review/reports/wave-37-3.md) |
| **132.** [Exact prescription of iterated conditional tail means, with an entire MGF](results/analysis-probability-and-optimization/wave-37-4-prescribed-conditional-tail-means/PROOF.md) | W37.4 | ⬜ | [✓](review/reports/wave-37-4.md) |
| **132.** [Exact covariance and uniform concentration for powers in random words](results/analysis-probability-and-optimization/wave-44-4-covariance-of-word-powers/PROOF.md) | W44.4 | ⬜ | [✓](review/reports/wave-44-4.md) |
| **132.** [Domatically perfect three-dimensional path grids](partials/wave-54-3-3d-domatically-perfect-grids/PROOF.md) | W54.3 | 🖥️ | [✓](review/reports/wave-54-3.md) |
| **132.** [Sharp convergence exponents for asymmetric Stengle interval problems](self-posed/wave-28-6-sharp-stengle-rates-asymmetric-odd-boundaries/PROOF.md) | W28.6 | ⬜ | [✓](review/reports/wave-28-6.md) |
| **136.** [Exact obstruction criterion and recognition for the sharp minimum-degree bound](results/graphs-and-algorithms/wave-26-6-sharp-grundy-total-degree-bound/PROOF.md) | W26.6 | ⚙️ | [✓](review/reports/wave-26-6.md) |
| **137.** [A degree-vector determinant formula for words without repeated bigrams](results/enumerative-combinatorics/wave-41-6-bigram-trail-determinant/PROOF.md) | W41.6 | ⚙️ | [✓](review/reports/wave-41-6.md) |
| **138.** [The normalized Fourier permanent converges p-adically along prime powers](self-posed/wave-48-5-cyclic-fourier-permanent-padic/PROOF.md) | W48.5 | ⚙️ | [✓](review/reports/wave-48-5.md) |
| **138.** [No finite-period Gaussian Ehrhart rule for odd-denominator squares](self-posed/wave-47-7-gaussian-square-no-finite-period/PROOF.md) | W47.7 | ⚙️ | [✓](review/reports/wave-47-7.md) |
| **140.** [One-pass near-optimal packing of disjoint subsequences](self-posed/wave-48-1-disjoint-subsequence-quantitative/PROOF.md) | W48.1 | ⬜ | [✓](review/reports/wave-48-1.md) |
| **141.** [The Archer–Laudone factor-of-three period equivalence is false](results/enumerative-combinatorics/wave-33-1-archer-laudone-fundamental-period/PROOF.md) | W33.1 | ✅ | [✓](review/reports/wave-33-1.md) |
| **141.** [Exact dyadic row maxima of Stern polynomials at every positive real argument](results/number-theory-and-additive/wave-13-7-stern-polynomial-row-maxima/PROOF.md) | W13.7 | ⚙️ | [✓](review/reports/wave-13-7.md) |
| **141.** [Which long diagonals force concurrence in a projective cube?](results/discrete-geometry-and-tilings/wave-45-7-cube-diagonal-concurrence/PROOF.md) | W45.7 | ⚙️ | [✓](review/reports/wave-45-7.md) |
| **144.** [A fixed symmetric power remembers the underlying permutation's cycle type](self-posed/wave-29-5-recovering-permutation-cycles-from-symmetric-powers/PROOF.md) | W29.5 | ⬜ | [✓](review/reports/wave-29-5.md) |
| **144.** [Balancing signs increases mixed sumsets of two same-step progressions](self-posed/wave-26-2-two-progressions-mixed-fold-monotonicity/PROOF.md) | W26.2 | ⚙️ | [✓](review/reports/wave-26-2.md) |
| **146.** [A uniform asymptotic for ordered edge-disjoint Cayley trees](partials/wave-43-5-disjoint-cayley-trees-uniform-asymptotics/PROOF.md) | W43.5 | ⚙️ | [✓ ✂️](review/reports/wave-43-5.md) |
| **146.** [Poisson windows for each fixed cycle rank in square-box percolation](partials/wave-47-8-percolation-fixed-cycle-rank-poisson/PROOF.md) | W47.8 | ⬜ | [✓](review/reports/wave-47-8.md) |
| **146.** [A change of D-finiteness at four identical compressed turns (self-posed)](self-posed/wave-36-2-grid-path-four-turns/PROOF.md) | W36.2 | ⚙️ | [✓](review/reports/wave-36-2.md) |
| **146.** [Minimum volume and a sharper second-dilation bound for empty simplices](self-posed/wave-51-8-empty-simplex-second-dilate-minimum/PROOF.md) | W51.8 | ⚙️ | [✓](review/reports/wave-51-8.md) |
| **150.** [The exact clumsy free packing number of every L-polyomino](results/discrete-geometry-and-tilings/wave-52-2-finite-free-l-classification/PROOF.md) | W52.2 | 🖥️ | [✓](review/reports/wave-52-2.md) |
| **150.** [The exact clumsy free packing number of every T-polyomino](results/discrete-geometry-and-tilings/wave-52-3-finite-free-t-classification/PROOF.md) | W52.3 | 🖥️ | [✓](review/reports/wave-52-3.md) |
| **152.** [The XOR-quotient orbit diverges exactly for even divisors](results/number-theory-and-additive/wave-60-4-xor-quotient-dynamics/PROOF.md) | W60.4 | ✅ | [✓](review/reports/wave-60-4.md) |
| **152.** [Exact minimum cyclic-swap distance in near-linear time](bijections-and-methods/wave-35-4-circular-adjacent-swap-distance/PROOF.md) | W35.4 | ⚙️ | [✓](review/reports/wave-35-4.md) |
| **152.** [Face numbers of comb order polytopes by iterated pyramids](bijections-and-methods/wave-45-1-comb-order-polytope-face-lattice/PROOF.md) | W45.1 | ⬜ | [✓](review/reports/wave-45-1.md) |
| **155.** [A uniform asymptotic for the linear longest-increasing-subsequence tail](results/enumerative-combinatorics/wave-12-8-linear-lis-tail/PROOF.md) | W12.8 | ⬜ | [✓](review/reports/wave-12-8.md) |
| **155.** [A uniform Hankel positivity window for long forbidden patterns](partials/wave-6-3-stieltjes-positivity-long-patterns/PROOF.md) | W6.3 | ⚙️ | [✓](review/reports/wave-6-3.md) |
| **155.** [The largest caterpillar in a uniform unlabelled tree](partials/wave-47-6-caterpillar-deletion-crt/PROOF.md) | W47.6 | ⚙️ | [✓](review/reports/wave-47-6.md) |
| **155.** [The spectrum of robust chromatic numbers with prescribed factor values](results/graphs-and-algorithms/wave-56-6-robust-chromatic-prescribed-unions/PROOF.md) | W56.6 | ⚙️ | [✓](review/reports/wave-56-6.md) |
| **155.** [The smallest missing fringe subtree in a uniform unordered tree](self-posed/wave-46-6-universal-fringe-coverage-unordered-trees/PROOF.md) | W46.6 | ⚙️ | [✓](review/reports/wave-46-6.md) |
| **160.** [The greedy one-common-bit sequence is a permutation](results/enumerative-combinatorics/wave-60-2-one-common-bit-greedy-permutation/PROOF.md) | W60.2 | ⬜ | [✓](review/reports/wave-60-2.md) |
| **Band 7 · Solid scoped contributions** (20) | | | |
| **161.** [Stronger obstructions for divisor-word witnesses](partials/wave-60-8-mo372973-divisor-word-growth/PROOF.md) | W60.8 | ⬜ | [✓](review/reports/wave-60-8.md) |
| **162.** [Neither domatic-game union invariant is determined by the four inputs](results/graphs-and-algorithms/wave-54-5-domatic-union-invariants/PROOF.md) | W54.5 | 🟡 | [✓](review/reports/wave-54-5.md) |
| **162.** [Convex polyominoes with the same projections can have different rook polynomials](results/enumerative-combinatorics/wave-34-8-rook-polynomial-projections/PROOF.md) | W34.8 | 🟡 | [✓](review/reports/wave-34-8.md) |
| **162.** [The specified dodecahedral tiling of Euclidean space is impossible](bijections-and-methods/wave-55-4-dodecahedral-tiling-spherical-remetricization/PROOF.md) | W55.4 | ⬜ | [✓](review/reports/wave-55-4.md) |
| **165.** [A direct statistic for the middle two Springer deformations](bijections-and-methods/wave-13-2-springer-parity-deformations/PROOF.md) | W13.2 | ⬜ | [✓](review/reports/wave-13-2.md) |
| **165.** [Exact track algorithms for restricted permutations](bijections-and-methods/wave-35-3-restricted-permutations-track-algorithms/PROOF.md) | W35.3 | ⚙️ | [✓](review/reports/wave-35-3.md) |
| **165.** [Every lattice of height at most three has a left-linear NCI construction](self-posed/wave-40-2-height-three-lattices-left-linear-nci/PROOF.md) | W40.2 | ⚙️ | [✓](review/reports/wave-40-2.md) |
| **168.** [The number of holes is a W[1]-hard parameter for weak-outerstring independent set](partials/wave-16-3-weak-outerstring-hole-hardness/PROOF.md) | W16.3 | ⚙️ | [✓ 🔧](review/reports/wave-16-3.md) |
| **168.** [Consecutive weights on an arithmetic progression: the one-hole classification](results/number-theory-and-additive/wave-48-7-consecutive-weight-spectra/PROOF.md) | W48.7 | 🟡 | [✓](review/reports/wave-48-7.md) |
| **168.** [Descent-refined rationality for every finitely based proper Catalan-word class](results/enumerative-combinatorics/wave-11-bp-catalan-descent-panel/PROOF.md) | W11.B' | ⬜ | [✓](review/reports/wave-11-bp.md) |
| **168.** [The first three binary nice-position conjectures](results/enumerative-combinatorics/wave-50-4-binary-clustered-nice-position-counts/PROOF.md) | W50.4 | ⚙️ | [✓ ✂️](review/reports/wave-50-4.md) |
| **172.** [Dividing a nonnegative difference of Gaussian products can create a negative coefficient](results/enumerative-combinatorics/wave-44-3-gaussian-quotient-counterexamples/PROOF.md) | W44.3 | 🟢 | [✓](review/reports/wave-44-3.md) |
| **173.** [Uniform finite local complexity for triangle-seeded Ammann–Beenker iterates](results/discrete-geometry-and-tilings/wave-53-5-ammann-beenker-uniform-flc/PROOF.md) | W53.5 | ⬜ | [✓](review/reports/wave-53-5.md) |
| **173.** [The exact extremizers for Cayley completion and Cayley edit distance](results/graphs-and-algorithms/wave-17-3-cayley-completion-extremizers/PROOF.md) | W17.3 | 🟡 | [✓](review/reports/wave-17-3.md) |
| **173.** [Balanced upper-set recursion still has superpolynomially many distinct inputs](results/posets-and-topology/wave-42-3-balanced-poset-memoization/PROOF.md) | W42.3 | ⬜ | [✓](review/reports/wave-42-3.md) |
| **173.** [A polynomial whose unit-distance graph has chromatic number four](results/graphs-and-algorithms/wave-43-3-four-chromatic-polynomial-curve/PROOF.md) | W43.3 | 🖥️ | [✓](review/reports/wave-43-3.md) |
| **177.** [An exact enumeration of unlabeled noncomplementary-neighborhood graphs](results/graphs-and-algorithms/wave-10-1-gessel-noncomplementary-unlabeled/PROOF.md) | W10.1 | ⚙️ | [✓](review/reports/wave-10-1.md) |
| **177.** [The exact lattice-point spectrum of a rotated integer-side square](results/discrete-geometry-and-tilings/wave-46-4-rotated-square-lattice-spectrum/PROOF.md) | W46.4 | ⚙️ | [✓](review/reports/wave-46-4.md) |
| **179.** [Every inverse-Gray sequence graph is planar, with treewidth at most three](self-posed/wave-57-6-inverse-gray-sequence-graph-planarity/PROOF.md) | W57.6 | ⚙️ | [✓](review/reports/wave-57-6.md) |
| **179.** [Toroidal ribbon height parity is controlled by Fourier twists](self-posed/wave-49-6-toroidal-ribbon-height-parity/PROOF.md) | W49.6 | ⚙️ | [✓](review/reports/wave-49-6.md) |
| **Band 8 · Specialized completions and partials** (25) | | | |
| **181.** [Noncomplete graphs with all prescribed neighborhood color classes](results/graphs-and-algorithms/wave-46-1-neighborhood-color-class/PROOF.md) | W46.1 | 🟡 | [✓](review/reports/wave-46-1.md) |
| **182.** [A domination bound for identifying codes beyond trees](results/graphs-and-algorithms/wave-24-5-identifying-codes-bipartite-domination/PROOF.md) | W24.5 | ⚙️ | [✓](review/reports/wave-24-5.md) |
| **183.** [Up to seven vertices per substitution template](partials/wave-2-4-directed-p4-seven-templates/PROOF.md) | W2.4 | 🖥️ | [✓](review/reports/wave-2-4.md) |
| **183.** [Sharp cycle-parity growth at a fixed weak-dual leaf count](partials/wave-54-4-weak-dual-leaf-cycle-ratios/PROOF.md) | W54.4 | ⬜ | [✓](review/reports/wave-54-4.md) |
| **183.** [Linear modulus error for semimagic permutation length](partials/wave-54-1-semimagic-quadratic-modulus-error/PROOF.md) | W54.1 | ⚙️ | [✓](review/reports/wave-54-1.md) |
| **186.** [The exact extremizers of prime-field subset parity bias](self-posed/wave-45-4-parity-bias-exact-extremizers/PROOF.md) | W45.4 | ⬜ | [✓](review/reports/wave-45-4.md) |
| **187.** [A uniform triangular prism needs five integer coordinates](results/discrete-geometry-and-tilings/wave-52-8-uniform-triangular-prism-minimum-dimension/PROOF.md) | W52.8 | ✅ | [✓](review/reports/wave-52-8.md) |
| **188.** [Which graded sets admit a symmetric interval enumerator?](results/posets-and-topology/wave-53-8-schur-positive-interval-posets/PROOF.md) | W53.8 | ⬜ | [✓](review/reports/wave-53-8.md) |
| **189.** [The sharp fixed-size error for two-sided permutation-subset orbits](results/enumerative-combinatorics/wave-13-6-two-sided-permutation-orbit-asymptotics/PROOF.md) | W13.6 | ⬜ | [✓ 🔧](review/reports/wave-13-6.md) |
| **189.** [Mean crossword rook counts from dilute corrections to intermediate density](results/enumerative-combinatorics/wave-32-2-sparse-crossword-rooks-supercritical/PROOF.md) | W32.2 | 🖥️ | [✓](review/reports/wave-32-2.md) |
| **189.** [Exact enumeration and growth of binary simultaneous cores](results/enumerative-combinatorics/wave-46-7-dyadic-simultaneous-core-counts/PROOF.md) | W46.7 | ⚙️ | [✓](review/reports/wave-46-7.md) |
| **192.** [Crown gamma vectors cannot be face vectors of flag complexes](results/posets-and-topology/wave-17-6-crown-gamma-complex-obstruction/PROOF.md) | W17.6 | 🟡 | [✓](review/reports/wave-17-6.md) |
| **192.** [Order 12 for every size in Burcroff–Defant Question 7.1](results/graphs-and-algorithms/wave-54-2-strong-avoidance-order-12/PROOF.md) | W54.2 | ⚙️ | [✓](review/reports/wave-54-2.md) |
| **192.** [A strict improvement to the first-moment upper exponent for LIS multiplicity](results/enumerative-combinatorics/wave-37-2-lis-multiplicity-upper-exponent/PROOF.md) | W37.2 | ⬜ | [✓](review/reports/wave-37-2.md) |
| **195.** [Permuted square dot products: alternative ring proof and exact field threshold](results/number-theory-and-additive/wave-48-6-permuted-squares-all-residues/PROOF.md) | W48.6 | 🖥️ | [✓](review/reports/wave-48-6.md) |
| **195.** [Minimum-swap grouping is NP-complete with one scattered symbol](self-posed/wave-47-5-grouping-one-scattered-symbol/PROOF.md) | W47.5 | ⚙️ | [✓](review/reports/wave-47-5.md) |
| **197.** [Exact nonrepetitive coloring polynomial for all trees of diameter at most five](partials/wave-12-3-nonrepetitive-diameter-five/PROOF.md) | W12.3 | ⚙️ | [✓](review/reports/wave-12-3.md) |
| **198.** [Rank-six quartic: proposed completion](projects/speyer-g-polynomial-and-panzer-n2/rank-six/rank-six-audit-map.md) | P2g | ⚙️ | [✓ ⚠️](review/reports/p2g.md) |
| **198.** [Crowding vanishing and the size-excess-two top coefficient](projects/speyer-g-polynomial-and-panzer-n2/proofs/crowding.md) | P2k | ⚙️ | [✓](review/reports/p2k.md) |
| **198.** [Composite graded fillers and prime-carry congruences](projects/sarkozy-sos-problem-7-1/mixed-sign-composite-graded-fillers.md) | P3f | ⚙️ | [✓](review/reports/p3f.md) |
| **201.** [A quadratic-time recurrence and an asymptotic for strictly alternating doubled multisets](results/enumerative-combinatorics/wave-33-8-strict-alternating-doubled-multisets/PROOF.md) | W33.8 | ⚙️ | [✓](review/reports/wave-33-8.md) |
| **201.** [A faster exact recursion for parity-alternating 321- and 123-avoiders](results/enumerative-combinatorics/wave-43-7-parity-alternating-321-avoiders/PROOF.md) | W43.7 | ⚙️ | [✓](review/reports/wave-43-7.md) |
| **203.** [Balanced antepenultimate proof chain](projects/speyer-g-polynomial-and-panzer-n2/balanced/README.md) | P2h | ⚙️ | [✓ ⚠️](review/reports/p2h.md) |
| **203.** [Two-ray, line-color and interface proof tools](projects/speyer-g-polynomial-and-panzer-n2/exact-tools/README.md) | P2i | ⚙️ | [✓](review/reports/p2i.md) |
| **203.** [Binary rank-seven quintic in specified triangle patterns](projects/speyer-g-polynomial-and-panzer-n2/rank-seven-conditional/README.md) | P2j | 🖥️ | [✓ ✂️](review/reports/p2j.md) |
| **Band 9 · Focused refinements** (28) | | | |
| **206.** [A formal-power-series proof of de Bruijn's Stirling coefficient identity](bijections-and-methods/wave-9-1-gessel-de-bruijn-formal-proof/PROOF.md) | W9.1 | ⚙️ | [✓](review/reports/wave-9-1.md) |
| **207.** [A noninductive proof of the unique-disjointness rectangle bound](bijections-and-methods/wave-10-6-unique-disjointness-noninductive/PROOF.md) | W10.6 | ⚙️ | [✓](review/reports/wave-10-6.md) |
| **207.** [An involutive proof of the two-antichain proper-merging formula](bijections-and-methods/wave-13-1-antichain-merging-involution/PROOF.md) | W13.1 | ⬜ | [✓](review/reports/wave-13-1.md) |
| **207.** [Three explicit descent-preserving bijections for Catalan words](bijections-and-methods/wave-11-g-catalan-2018-descent-bijections/PROOF.md) | W11.G | ⚙️ | [✓](review/reports/wave-11-g.md) |
| **207.** [Lattice polygons as lattice points in double pyramids](bijections-and-methods/wave-52-7-polygon-lattice-double-pyramids/PROOF.md) | W52.7 | ⚙️ | [✓](review/reports/wave-52-7.md) |
| **211.** [Exact probability for a p-adic random image with two subgroup constraints](results/algebra-and-coding/wave-53-4-sato-haar-matrix-subgroups/PROOF.md) | W53.4 | ⚙️ | [✓](review/reports/wave-53-4.md) |
| **211.** [The pointwise sign of the odd-power cosine convolution](results/analysis-probability-and-optimization/wave-34-4-discrete-cosine-convolution-sign/PROOF.md) | W34.4 | ⚙️ | [✓](review/reports/wave-34-4.md) |
| **213.** [Periodic mixtures for every rectangular rotation coding](partials/wave-55-7-rectangle-coding-periodic-mixtures/PROOF.md) | W55.7 | ⚙️ | [✓](review/reports/wave-55-7.md) |
| **213.** [Short exchanges for even extremal path partitions](partials/wave-16-7-even-extremal-path-partitions/PROOF.md) | W16.7 | ⬜ | [✓](review/reports/wave-16-7.md) |
| **213.** [A sharp linear bound for equilateral subgroups of the geodesic l1 and l2 tori](partials/wave-14-7-equilateral-torus-subgroups/PROOF.md) | W14.7 | ⚙️ | [✓](review/reports/wave-14-7.md) |
| **213.** [Exposed weight fibers: positivity is equivalent to being a join](partials/wave-15-4-weighted-ehrhart-exposed-fibers/PROOF.md) | W15.4 | ⚙️ | [✓](review/reports/wave-15-4.md) |
| **213.** [(4321,4231)-avoiding involutions: F(x, y₀) is not D-finite for any fixed y₀ > 0](results/enumerative-combinatorics/wave-20-4-involutions-4321-4231-non-d-finite/PROOF.md) | W20.4 | ⬜ | [✓](review/reports/wave-20-4.md) |
| **218.** [Pair-labelled graphs with small local nonedge matchings](partials/wave-49-4-pair-labelled-graph-edge-bounds/PROOF.md) | W49.4 | ⚙️ | [✓](review/reports/wave-49-4.md) |
| **218.** [A 4/3 obstruction to multiplicative equitable coloring](partials/wave-18-2-equitable-block-graph-four-thirds/PROOF.md) | W18.2 | ⚙️ | [✓](review/reports/wave-18-2.md) |
| **220.** [The full fixed-point law of a nearly increasing permutation](self-posed/wave-31-6-near-increasing-fixed-point-law/PROOF.md) | W31.6 | ⚙️ | [✓](review/reports/wave-31-6.md) |
| **220.** [Many strongly balanced graphs of logarithmic girth at every fixed sparse density](self-posed/wave-48-3-many-strongly-balanced-graphs/PROOF.md) | W48.3 | ⬜ | [✓](review/reports/wave-48-3.md) |
| **220.** [Reverse-complement windows: parity correction and a sharp exponential count](self-posed/wave-49-3-reverse-complement-window-probability/PROOF.md) | W49.3 | ⬜ | [✓](review/reports/wave-49-3.md) |
| **220.** [The asymptotic constant 1/8 for 321-avoiding two-level alpha-comb extensions](results/enumerative-combinatorics/wave-32-5-alpha-comb-two-level-321-asymptotic/PROOF.md) | W32.5 | ⚙️ | [✓ ✂️](review/reports/wave-32-5.md) |
| **224.** [The Hopkins–Weiler hill inequality: when it is strict](results/graphs-and-algorithms/wave-5-5-poset-hill-strictness/PROOF.md) | W5.5 | ⚙️ | [✓](review/reports/wave-5-5.md) |
| **224.** [A generating function and root obstructions for semipermutation Eulerian numbers](results/enumerative-combinatorics/wave-37-8-semipermutation-eulerian-transform/PROOF.md) | W37.8 | ⚙️ | [✓](review/reports/wave-37-8.md) |
| **224.** [A direct formula for XOR triples of upper binary intervals](results/number-theory-and-additive/wave-44-2-dyadic-xor-interval-correlation/PROOF.md) | W44.2 | ⬜ | [✓](review/reports/wave-44-2.md) |
| **227.** [A linear lower bound for the word version of de Bruijn–Erdős](partials/wave-35-6-de-bruijn-erdos-for-words-linear/PROOF.md) | W35.6 | ⬜ | [✓](review/reports/wave-35-6.md) |
| **227.** [Dense unlabelled graphs with a prescribed number of components](partials/wave-48-4-dense-unlabelled-graphs-components/PROOF.md) | W48.4 | ⚙️ | [✓](review/reports/wave-48-4.md) |
| **227.** [Sharp certificate and atlas tradeoffs for product posets](partials/wave-17-4-poset-grid-atlas-tradeoff/PROOF.md) | W17.4 | ⚙️ | [✓](review/reports/wave-17-4.md) |
| **227.** [A period-two atom of length twelve (in fact, a pair)](partials/wave-12-2-fundamental-period-two-counterexample/PROOF.md) | W12.2 | 🟡 | [✓](review/reports/wave-12-2.md) |
| **227.** [The Ahlswede–Cai–Zhang formula for exact cross-intersection sizes 3 through 12](partials/wave-36-3-uniform-cross-intersections-through-twelve/PROOF.md) | W36.3 | 🖥️ | [✓](review/reports/wave-36-3.md) |
| **232.** [The extremal and near-extremal cross-exact-one pairs](self-posed/wave-34-5-cross-one-extremizers/PROOF.md) | W34.5 | ⚙️ | [✓](review/reports/wave-34-5.md) |
| **232.** [The first correction for a random grid permutation with no preserved adjacency](self-posed/wave-60-3-directed-grid-overlap-sharp-asymptotics/PROOF.md) | W60.3 | ⚙️ | [✓](review/reports/wave-60-3.md) |
| **Band 10 · Narrow exact results** (15) | | | |
| **234.** [A fixed transfer for bounded signed displacement, and no higher R-match](results/enumerative-combinatorics/wave-10-7-signed-displacement-no-pop-match/PROOF.md) | W10.7 | ⚙️ | [✓](review/reports/wave-10-7.md) |
| **234.** [An exact two-rank formula for the number of odd descent-set counts](results/enumerative-combinatorics/wave-34-3-descent-set-odd-count/PROOF.md) | W34.3 | ⚙️ | [✓](review/reports/wave-34-3.md) |
| **234.** [The asymptotic for doubly alternating permutations](results/enumerative-combinatorics/wave-34-7-doubly-alternating-asymptotic/PROOF.md) | W34.7 | ⚙️ | [✓](review/reports/wave-34-7.md) |
| **237.** [The domination number of C(269;1,12) is 56](results/graphs-and-algorithms/wave-49-8-circulant-jump12-exact-on-4-mod-5/PROOF.md) | W49.8 | 🖥️ | [✓](review/reports/wave-49-8.md) |
| **237.** [The exact multiset dimension of height-four king strips](results/graphs-and-algorithms/wave-52-5-king-strips-height-four/PROOF.md) | W52.5 | 🖥️ | [✓](review/reports/wave-52-5.md) |
| **237.** [A circulant whose nonzero adjacency determinant survives every vertex deletion](results/graphs-and-algorithms/wave-35-7-adjacency-determinant-every-vertex/PROOF.md) | W35.7 | ⚙️ | [✓](review/reports/wave-35-7.md) |
| **240.** [No single partially ordered pattern counts marked ternary compositions](results/enumerative-combinatorics/wave-10-8-ternary-composition-levels-no-pop/PROOF.md) | W10.8 | ⬜ | [✓](review/reports/wave-10-8.md) |
| **241.** [An exact recurrence for Williams's cyclic edge labels](results/enumerative-combinatorics/wave-53-2-williams-cyclic-labelings/PROOF.md) | W53.2 | ⚙️ | [✓](review/reports/wave-53-2.md) |
| **241.** [The four-record enumerator of alternating permutations](results/enumerative-combinatorics/wave-56-1-four-records-on-alternating-permutations/PROOF.md) | W56.1 | ⚙️ | [✓](review/reports/wave-56-1.md) |
| **241.** [Closed-form local multiset dimension of bare theta graphs](results/graphs-and-algorithms/wave-52-4-bicyclic-local-multiset/PROOF.md) | W52.4 | 🖥️ | [✓ ✂️](review/reports/wave-52-4.md) |
| **241.** [Oppositely nested palettes minimize bipartite list-edge-coloring counts](self-posed/wave-58-2-oppositely-nested-vertex-palettes/PROOF.md) | W58.2 | ⬜ | [✓](review/reports/wave-58-2.md) |
| **241.** [Packing total coloring of complete multipartite graphs](results/graphs-and-algorithms/wave-24-6-packing-total-cones/PROOF.md) | W24.6 | ⚙️ | [✓ ❌](review/reports/wave-24-6.md) |
| **241.** [Balanced binary arrays: asymptotic with its first correction](results/enumerative-combinatorics/wave-12-7-six-column-margins/PROOF.md) | W12.7 | ⚙️ | [✓](review/reports/wave-12-7.md) |
| **241.** [First-moment asymptotics for 132 and 312 occurrences on (12;1→3)-avoiders](results/enumerative-combinatorics/wave-51-1-fu-yang-arrow-avoider-triple-series/PROOF.md) | W51.1 | ⚙️ | [✓](review/reports/wave-51-1.md) |
| **248.** [Which composition ideals have the same subword enumerator?](self-posed/wave-32-1-composition-ideal-enumerator-classification/PROOF.md) | W32.1 | ⚙️ | [✓](review/reports/wave-32-1.md) |
| **Band 11 · Companions and limited advances** (18) | | | |
| **249.** [Counting connected vertex orderings on split graphs: verification companion](results/graphs-and-algorithms/wave-41-7-sweepout-counting-hardness/PROOF.md) | W41.7 | ⚙️ | [✓](review/reports/wave-41-7.md) |
| **250.** [Barriers to local repair](projects/colorful-convex-partitions/19-characteristic-barrier.md) | P1f | 🖥️ | [✓](review/reports/p1f.md) |
| **251.** [Granvik's odd-column row sums have sixteen or seventeen zeros](results/number-theory-and-additive/wave-57-7-granvik-odd-row-sums/PROOF.md) | W57.7 | ⬜ | [✓](review/reports/wave-57-7.md) |
| **251.** [Signed Eulerian subgraphs in a union of two directed Hamiltonian cycles](partials/wave-6-5-hamiltonian-eulerian-exact-mean/PROOF.md) | W6.5 | ⚙️ | [✓](review/reports/wave-6-5.md) |
| **251.** [Finite extremal obstructions for the distinguishing index](partials/wave-49-7-distinguishing-index-extremal-core/PROOF.md) | W49.7 | 🖥️ | [✓](review/reports/wave-49-7.md) |
| **254.** [Exact enumeration of the size-five equal-line-sum triangular arrays](results/enumerative-combinatorics/wave-12-5-triangular-arrays-exact/PROOF.md) | W12.5 | ⚙️ | [✓](review/reports/wave-12-5.md) |
| **254.** [The STS(9) = AG(2,3) incidence graph has complex minimum semidefinite rank 15](results/graphs-and-algorithms/wave-32-8-deaett-hall-affine-plane-minimum-rank/PROOF.md) | W32.8 | ⚙️ | [✓](review/reports/wave-32-8.md) |
| **254.** [The common points of many pencils of lines](results/discrete-geometry-and-tilings/wave-47-1-common-points-of-pencils/PROOF.md) | W47.1 | ⬜ | [✓](review/reports/wave-47-1.md) |
| **257.** [The maximum letter at position j of the least necklace rotation](bijections-and-methods/wave-44-7-necklace-fixed-max-position/PROOF.md) | W44.7 | ⚙️ | [✓](review/reports/wave-44-7.md) |
| **257.** [The dyadic block formula and the A078121 row identity](bijections-and-methods/wave-50-1-non-squashing-dyadic-row-polynomials/PROOF.md) | W50.1 | ⚙️ | [✓](review/reports/wave-50-1.md) |
| **257.** [Real-rooted order polytopes of layered posets with matching gaps (Wave 7 #7)](partials/wave-7-7-graded-poset-matching-gaps-real-roots/PROOF.md) | W7.7 | ⬜ | [✓](review/reports/wave-7-7.md) |
| **257.** [Sparse exact-size homology sectors on the square torus](results/posets-and-topology/wave-47-4-sparse-homology-sectors-of-torus/PROOF.md) | W47.4 | ⬜ | [✓](review/reports/wave-47-4.md) |
| **261.** [The sharp four-special-direction threshold persists over prime-power fields](self-posed/wave-20-5-four-special-directions-prime-powers/PROOF.md) | W20.5 | 🖥️ | [✓](review/reports/wave-20-5.md) |
| **261.** [Finite-size reversal in the Mallows fixed-point curve](self-posed/wave-49-5-mallows-odd-finite-nonmonotonicity/PROOF.md) | W49.5 | ⬜ | [✓](review/reports/wave-49-5.md) |
| **263.** [Complete finite matroid replays](projects/speyer-g-polynomial-and-panzer-n2/finite/AUDIT.md) | P2l | 🖥️ | [✓](review/reports/p2l.md) |
| **263.** [Quartic finite lifts, protected fillers and repair obstructions](projects/sarkozy-sos-problem-7-1/mixed-sign-quartic-universal-clean-lift.md) | P3g | 🖥️ | [✓](review/reports/p3g.md) |
| **265.** [Integral diagonal forms of powers of the ribbon transition minus identity](self-posed/wave-39-3-ribbon-transition-integral-powers/PROOF.md) | W39.3 | ⚙️ | [✓](review/reports/wave-39-3.md) |
| **265.** [The V-poset product has nonnegative integer coefficients for all parameters](partials/wave-4-7-v-poset-general-positivity/PROOF.md) | W4.7 | ⚙️ | [✓](review/reports/wave-4-7.md) |
<!-- generated:ranking:end -->

### Results by field

For specialists: each field page lists that field's results in ranking order with source and scope, followed by the field's entries that live in other folders.

<!-- generated:fields:begin -->
| Field | Field page | Results | Methods | Partials | Self-posed | Project groups | All |
|---|---|---:|---:|---:|---:|---:|---:|
| **Permutations, Words & Enumeration** | [`results/enumerative-combinatorics/`](results/enumerative-combinatorics/README.md) | 45 | 7 | 7 | 9 | 0 | 68 |
| **Graphs, Algorithms & Games** | [`results/graphs-and-algorithms/`](results/graphs-and-algorithms/README.md) | 42 | 2 | 16 | 8 | 0 | 68 |
| **Discrete Geometry & Tilings** | [`results/discrete-geometry-and-tilings/`](results/discrete-geometry-and-tilings/README.md) | 21 | 3 | 6 | 4 | 6 | 40 |
| **Posets, Set Systems & Topology** | [`results/posets-and-topology/`](results/posets-and-topology/README.md) | 11 | 3 | 4 | 2 | 12 | 32 |
| **Number Theory & Additive Combinatorics** | [`results/number-theory-and-additive/`](results/number-theory-and-additive/README.md) | 13 | 0 | 3 | 2 | 7 | 25 |
| **Algebra & Coding** | [`results/algebra-and-coding/`](results/algebra-and-coding/README.md) | 11 | 1 | 2 | 5 | 0 | 19 |
| **Analysis, Probability & Optimization** | [`results/analysis-probability-and-optimization/`](results/analysis-probability-and-optimization/README.md) | 9 | 0 | 4 | 1 | 0 | 14 |
| **Total** | | **152** | **16** | **42** | **31** | **25** | **266** |
<!-- generated:fields:end -->

### Review status

<!-- generated:review-status:begin -->
**266 of 266** ranked contributions have been reviewed in the verification campaign that started in December 2026. Each has had one review pass.

| Band | Entries | Reviewed |
|---|---:|---:|
| 1. Flagships | 10 | 10 |
| 2. Major advances | 28 | 28 |
| 3. Strong general results | 40 | 40 |
| 4. Strong scoped advances | 21 | 21 |
| 5. Strong specialized results | 22 | 22 |
| 6. Substantial contributions | 39 | 39 |
| 7. Solid scoped contributions | 20 | 20 |
| 8. Specialized completions and partials | 25 | 25 |
| 9. Focused refinements | 28 | 28 |
| 10. Narrow exact results | 15 | 15 |
| 11. Companions and limited advances | 18 | 18 |

Verdicts: 253 `VERIFIED`, 6 `SCOPE-CHANGED`, 4 `VERIFIED-AFTER-REPAIR`, 2 `GAP-OPEN`, 1 `REFUTED`. What a review covers, the evidence for each verdict and the limitations: [`review/README.md`](review/README.md) and [`review/LEDGER.md`](review/LEDGER.md).
<!-- generated:review-status:end -->

The campaign is an AI review, not peer review. Its protocol is in [`review/README.md`](review/README.md); each reviewed result has an evidence report in [`review/reports/`](review/reports/).

### How to read an entry

Each entry is a folder with a `PROOF.md`, optional `supporting/` notes and optional `checks/` code. The header of every `PROOF.md` gives the ID, field, source problem, status icon and a scope and prior-work credit line.

Entries that have been through the verification campaign also contain the exact statement with every definition it needs, a section saying what was already known and what is new, and a reproducibility section (command, dependencies, expected output, and whether the proof depends on the computation). Their header links to the evidence report. Unreviewed entries may still lack some of this.

### Replaying the checks

```bash
pip install -r review/requirements.txt
```

```bash
bash review/tools/replay_all.sh
```

The second command runs every bundled Python check once with no arguments and records exit code, runtime and last output line. Compare with [`review/replay-baseline.tsv`](review/replay-baseline.tsv): 223 of the 241 scripts bundled before the campaign ran to completion, and the 18 that need arguments or do not run as shipped are listed in [`review/ARCHIVE-REQUESTS.md`](review/ARCHIVE-REQUESTS.md). A script that runs is not a verified claim; what each check establishes is stated in the entry's reproducibility section. C++ checks need a C++17 compiler; see [`METHODOLOGY.md`](METHODOLOGY.md#replay-environment--external-dependencies) for other optional dependencies.

---

## Deep Multi-Theorem Projects (3 Packets)

| ID | Project | Target Problem | Core Scope | Status |
|---|---|---|---|:---:|
| [**P1**](projects/colorful-convex-partitions/README.md) | **[Colorful Convex Partitions (Holmsen–Kynčl–Valculescu)](projects/colorful-convex-partitions/README.md)** | [Holmsen–Kynčl–Valculescu (2016), Conj. 3 (arXiv:1602.02264)](https://arxiv.org/abs/1602.02264) | Prime-group existence for all feasible finite profiles, new 3D coverage regimes, clustered-majority theorem, and exact first-cut binary recursion obstructions. | 🖥️ |
| [**P2**](projects/speyer-g-polynomial-and-panzer-n2/README.md) | **[Speyer’s g-Polynomial Positivity & Panzer’s N₂ Formulas](projects/speyer-g-polynomial-and-panzer-n2/README.md)** | [Speyer (2006/2009, arXiv:math/0603551); Fink–Shaw–Speyer (2024); Panzer (2025, arXiv:2506.18788)](https://arxiv.org/abs/math/0603551) | Quadratic nonnegativity and connected-minor monotonicity for all matroids, nominal penultimate nonnegativity, coefficientwise positivity through nominal degree five and cubic nonnegativity through six, and uniform proofs of Panzer’s N₂ formulas for K_{3,n}, K_{1,1,1,n}, and K_n. The rank-six quartic and balanced antepenultimate remain proposed. | 🖥️ |
| [**P3**](projects/sarkozy-sos-problem-7-1/README.md) | **[Sárközy–Sós Problem 7.1 (Eventually Constant Ordered Representations)](projects/sarkozy-sos-problem-7-1/README.md)** | [Sárközy–Sós Problem 7.1 (cf. Hegarty 2008, Cilleruelo–Rué 2009, Rué–Spiegel 2020, Táfula 2026)](https://arxiv.org/abs/1802.07597) | Classification of positive coefficient lists in every arity >= 3 with attainable constants and onset algorithm, ordered zero-total existence & sharp large-constant divisor, signed lengths 2–4 outside the named opposite-pair family, and c >= 88 lower bound in the loopless quartic progression. | 🖥️ |

---

## Courtesy Policy for Follow-Ups on Recent Preprints

Out of courtesy to authors of very recent preprints (Oct–Dec 2026, `arXiv:2610.*`–`arXiv:2612.*`) who may still be working on their own follow-ups, **12** clean drafts are held privately and listed only by SHA-256 hashes committing to their exact frozen bytes. Any listed author is welcome to email `adrian.vazquez.velasco@uvigo.alumnado.gal` to inspect the draft. The list is in [`WITHHELD-Q4-2026.md`](WITHHELD-Q4-2026.md).

---

## License

Proofs and text are released under **CC BY 4.0**; code and verification scripts under **MIT**. The full terms are in [`LICENSE`](LICENSE).

For full transparency, [`METHODOLOGY.md`](METHODOLOGY.md) describes how the results were generated and triaged, [`EXCLUSIONS.md`](EXCLUSIONS.md) lists everything omitted, and [`catalog.tsv`](catalog.tsv) is a single machine-readable index of all 244 public entries.
