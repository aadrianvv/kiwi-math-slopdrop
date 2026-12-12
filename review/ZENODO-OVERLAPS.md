# Overlap with one author's Zenodo preprints

**Status: 18 rows are verified against the PDFs (first table below); the other rows are
candidates from titles and abstracts.**

Two entries reviewed on 11 December (Wave 53.1, Wave 15.3) turned out to match Zenodo preprints
posted by the same author on the same day, 3 December 2026. That author (Zixuan He, affiliation
given as University of Glasgow) has 7,297 Zenodo records dated 30 November to 10 December 2026,
most of them short notes on open questions from recent papers, MathOverflow and OEIS: the same
kind of source this repository uses.

On 11 December the coordinator downloaded the title and abstract of every one of those records
through the Zenodo API and compared them with all 252 catalog entries, by shared source
identifiers (arXiv number, MathOverflow question number, OEIS number, DOI) and by text
similarity. The abstracts of the best candidates were then read against each entry's scope line.

## How overlaps are handled (owner's decision, 12 December 2026)

The initial public-release snapshot is timestamped 10 December 2026, 07:26 UTC. The review uses this time as a comparison cutoff, not as evidence of when the repository first became readable. For Zenodo, it uses the public record creation time.

| Other work made public | Handling | Entries so far (verified against the other work) |
|---|---|---|
| Before 2 December 2026 | Removed if the entry adds nothing to the earlier work; otherwise rescoped, credited and moved down ([log](RANKING-CHANGES.md)) | Removed: Wave 2.3, 54.7, 56.2, 10.5 (Z. He); Wave 19.3 (B. Zuo, Zenodo 10.5281/zenodo.24554683, 26 Nov 2026); Wave 11.C (Gao–Kitaev 2019); Wave 8.6 (Ghosal–Goenka–Keevash, arXiv:2509.06935, 2025); Wave 53.3 (B. Zhang, Zenodo 10.5281/zenodo.23655610, 26 Oct 2026). Rescoped: Wave 12.7 (congruence proved earlier, manuscript of 29 Nov 2026); Wave 51.1 (recurrence in Z. He, 10.5281/zenodo.24668598, 30 Nov 2026, 05:40 UTC, found in the entry's review); Wave 20.4, 13.4, 52.4, 32.5 (the record for 32.5 is 10.5281/zenodo.24700781). Credited and moved down: Wave 58.2 (D. Tague, Zenodo 10.5281/zenodo.23018085, 28 Sep 2026). Compared and found not to overlap: Wave 54.2 ([comparison](notes/zenodo-compare-pre-dec2.md)) |
| 2 December to 10 December 2026, 07:26 UTC | "Independent overlapping work" notice in the proof file; `PARALLEL-WORK` in the report | Wave 1.1, 5.6, 15.3, 15.7, 41.6, 45.7, 53.1 (Z. He); Wave 10.1, 13.6, 26.6, 34.4, 34.8, 37.2, 43.7, 44.2, 55.7, 5.5, 34.3 and 53.2 (Z. He; for 34.3 the records are 10.5281/zenodo.25029547 and 25030319 of 10 Dec, 02:11 and 03:13 UTC; the 53.2 record, 10.5281/zenodo.24807904 of 4 Dec 01:53 UTC, was found in the entry's review and has everything in the entry except its n = 8 count); Wave 33.1 (T. Newton); Wave 54.1 (M. Öztürk, preprint of 6 Dec 2026, 14:50 UTC); Wave 57.7 (Left to Solve Lean record mo-501319, 2–5 Dec; exact time not read); Wave 46.7 (Left to Solve Lean record mo-402670, proved 6–7 Dec; the statement was a public target from 29 Nov); Wave 16.2 (Blanco et al. II, arXiv:2612.09987) |
| After 10 December 2026, 07:26 UTC | Cited as a later record; classification unchanged | Wave 3.7, 36.4, 42.2 (records created 08:00–08:01 UTC); Wave 59.2, 27.8, 22.7, 13.2, 53.5, 9.1, 56.1, 37.8 (variance part only), 50.1 (10.5281/zenodo.25117758, 12 Dec) |

The notices are listed in [`overlap-notices.tsv`](overlap-notices.tsv) and written by
`tools/overlap_notices.py`. Wave 22.7, 27.8 and 38.1 already carried a parallel-work notice for
FlareZ123/sniper (8 December 2026) from before the campaign; it is unchanged. Candidates in
tables A to C that have not been compared with the PDF get no notice until their review confirms
the overlap. The historical A/B tables below use an earlier screening cutoff, 9 December 2026 at 12:21 UTC. The release classification uses the dates in the table above.
Ranks in those tables are the ranks of 11 December 2026; eight entries have since been removed
(Wave 2.3, 11.C, 54.7, 56.2, 10.5, 19.3, 8.6, 53.3) and later ranks have shifted.

## Verified against the PDFs (as of 11 December 2026)

Details for the first fourteen are in [`notes/zenodo-compare-reviewed.md`](notes/zenodo-compare-reviewed.md);
the others are in the entries' review reports. "Before" and "after" in this table refer to the historical screening cutoff (9 December 2026, 12:21 UTC).

| Rank | ID | Record | Result of the comparison | Method | Record vs screening cutoff |
|---:|---|---|---|---|---|
| 1 | Wave 3.7 | [25038504](https://doi.org/10.5281/zenodo.25038504) | Same theorem | different construction | after |
| 9 | Wave 1.1 | [24858577](https://doi.org/10.5281/zenodo.24858577) | Same theorem; the entry adds sharpness of the exponent and a second proof | same as the entry's second proof | before |
| 12 | Wave 36.4 | [25038350](https://doi.org/10.5281/zenodo.25038350) | Same theorem; the entry adds the joint law with R_n, the record adds convergence of all moments | same route | after |
| 17 | Wave 5.6 | [25035614](https://doi.org/10.5281/zenodo.25035614) | Entry stronger: the record has the same 254163 counterexample, the infinite families are only in the entry | same | after |
| 23 | Wave 15.7 | [25036636](https://doi.org/10.5281/zenodo.25036636) | Record stronger: same answer with a smaller size exponent | variant | after |
| 36 | Wave 13.4 | [24668448](https://doi.org/10.5281/zenodo.24668448) | Partial overlap: the record gives per-length counts at every depth and a series for unlimited depth, which the entry does not treat | different | before |
| 40 | Wave 27.8 | [25067709](https://doi.org/10.5281/zenodo.25067709) | Same theorem | variant | after |
| 42 | Wave 20.4 | [24700524](https://doi.org/10.5281/zenodo.24700524) | Same theorem; the entry adds the statement for every fixed y0 > 0 | same | before |
| 46 | Wave 42.2 | [25038366](https://doi.org/10.5281/zenodo.25038366) | Same theorem; the entry's finite-horizon error is sharper | same | after |
| 49 | Wave 59.2 | [25040500](https://doi.org/10.5281/zenodo.25040500) | Same theorem | same | after |
| 82 | Wave 53.1 | [24797658](https://doi.org/10.5281/zenodo.24797658) | Same theorem | same reduction | before |
| 93 | Wave 43.8 | [24767679](https://doi.org/10.5281/zenodo.24767679) | Partial overlap: the record answers the original D6 question; the entry's weighted extension is not in it | different | before |
| 94 | Wave 57.5 | [25040500](https://doi.org/10.5281/zenodo.25040500) | Different: the record treats the other clause of the same question (Wave 59.2) | – | after |
| 101 | Wave 2.3 | [24668302](https://doi.org/10.5281/zenodo.24668302) | Record stronger: every real height, birational version, full distribution | different | before |
| 103 | Wave 15.3 | [24799219](https://doi.org/10.5281/zenodo.24799219) | Same theorem | closely parallel construction | before |
| 119 | Wave 22.7 | [25067709](https://doi.org/10.5281/zenodo.25067709) | Same theorem | same | after |
| 140 | Wave 41.6 | [25030142](https://doi.org/10.5281/zenodo.25030142) | Record stronger: same formula, and the full asymptotic | same formula | after |
| 144 | Wave 45.7 | [25026090](https://doi.org/10.5281/zenodo.25026090) | Entry stronger: the record answers both source questions by the same construction; the entry adds a criterion for prescriptions of any size | same construction | after |

Two findings from other authors, outside the comparison this file is about: Wave 33.1 is refuted
in both directions in T. Newton, Zenodo 10.5281/zenodo.24876832 (5 December 2026), and Wave 16.2
is Theorems 4–5 of Blanco et al. II, arXiv:2612.09987 (December 2026).

## What this does and does not establish

- A row in the first two tables means the record's abstract states the entry's headline theorem,
  or a stronger one. It does not mean the proofs agree, and it says nothing about which was
  written first.
- Record-creation and release-snapshot timestamps do not establish drafting dates or priority. The historical screening tables, which group candidate abstracts by an earlier date, do not determine the release labels.
- The comparison covers one author. Other people post similar notes on Zenodo (the review has
  met Schubr and Ferudun), and they are not covered here.
- Text matching can miss a record whose abstract uses different vocabulary, so absence from this
  file is not a clearance.

## A. Same theorem; the Zenodo record predates the historical screening cutoff (11)

| Rank | ID | Reviewed | Zenodo record | Created (UTC) | Record title | What the record's abstract states |
|---:|---|:-:|---|---|---|---|
| 9 | Wave 1.1 | ✓ | [24858577](https://doi.org/10.5281/zenodo.24858577) | 2026-12-05 09:51 | An Eulerian limit for local Ehrhart polynomials at large lattice width | Nill’s Conjecture 1.3: above a width threshold the local h*-polynomial has positive coefficients and distinct real roots; Eulerian limit. |
| 42 | Wave 20.4 | ✓ | [24700524](https://doi.org/10.5281/zenodo.24700524) | 2026-12-01 00:51 | Infinitely many simple poles in a pattern-avoiding involution series | Neither the length series nor its descent refinement for (4321,4231)-avoiding involutions is D-finite (infinitely many poles). |
| 82 | Wave 53.1 | ✓ | [24797658](https://doi.org/10.5281/zenodo.24797658) | 2026-12-03 20:42 | Exact enumeration of Chapuy's w-trees for arbitrary words | Chapuy’s w-tree count for arbitrary words (already recorded in the review report). |
| 101 | Wave 2.3 | ✓ | [24668302](https://doi.org/10.5281/zenodo.24668302) | 2026-11-30 05:34 | Coupled transfers on trapezoid posets | Rowmotion mean H·ab/(a+b) on rectangle and trapezoid at every real cap H; the height-one antichain case is included. Stronger than the entry. |
| 103 | Wave 15.3 | ✓ | [24799219](https://doi.org/10.5281/zenodo.24799219) | 2026-12-03 21:19 | Limiting Derangement Proportions and Identical Enumeration in Permutation Classes | Every x in [0,1] is a limiting derangement proportion, at one common growth rate (already recorded in the review report). |
| 180 | Wave 10.1 | – | [24859268](https://doi.org/10.5281/zenodo.24859268) | 2026-12-05 10:13 | Unlabeled graphs with no complementary open neighborhoods: exact enumeration by signed partitions | Gessel’s question: exact enumeration of unlabeled graphs with no complementary open neighbourhoods, by signed partitions. |
| 185 | Wave 52.4 | – | [24669976](https://doi.org/10.5281/zenodo.24669976) | 2026-11-30 05:59 | Unordered distance profiles across rooted graph attachments | Alfarisi et al. Open Problem 3.1: local multiset dimension of bicyclic graphs with intersecting cycles, including the theta-core criterion. |
| 186 | Wave 54.7 | – | [24700487](https://doi.org/10.5281/zenodo.24700487) | 2026-12-01 00:51 | Even run profiles of flattened Stirling permutations | Explicit product formula for flattened Stirling permutations with a prescribed profile of even run lengths. |
| 222 | Wave 55.7 | – | [24768075](https://doi.org/10.5281/zenodo.24768075) | 2026-12-03 09:30 | Exact periodic mixtures for two-by-two marginals of rectangular torus rotations | MO 516372 (update): exact periodic mixtures for the four-cell law of every rectangular torus rotation. |
| 244 | Wave 56.2 | – | [24668530](https://doi.org/10.5281/zenodo.24668530) | 2026-11-30 05:39 | Coordinates, lattices and dynamics of pipe dreams | Billey–McCausland–Minnerath Problem 6.1: an O(n²) ordered-row test for the tableaux (the record treats four of the paper’s questions). |
| 252 | Wave 10.5 | – | [24668602](https://doi.org/10.5281/zenodo.24668602) | 2026-11-30 05:40 | Exact enumeration of rotational four-pattern chains | Eğecioğlu–Gaiser–Yin Open Question 6.2: exact enumeration of rotational four-pattern chains. |

## B. Same theorem; the Zenodo record was created after the historical screening cutoff (19)

These records were checked against the historical screening cutoff, not against repository visibility.

| Rank | ID | Reviewed | Zenodo record | Created (UTC) | Record title | What the record's abstract states |
|---:|---|:-:|---|---|---|---|
| 1 | Wave 3.7 | ✓ | [25038504](https://doi.org/10.5281/zenodo.25038504) | 2026-12-10 08:01 | Every Ehrhart coefficient-period sequence has a convex realisation | Every list of positive coefficient periods (leading period 1) is realised by a convex rational polytope, in every dimension. |
| 12 | Wave 36.4 | ✓ | [25038350](https://doi.org/10.5281/zenodo.25038350) | 2026-12-10 08:00 | The minimum first label of a longest increasing subsequence | M_n/√n ⇒ Y with P(Y>s)=e^(−s)/(1+s) and E M_n ~ e·E₁(1)·√n (MO 510614), by a planar Poisson embedding. |
| 23 | Wave 15.7 | ✓ | [25036636](https://doi.org/10.5281/zenodo.25036636) | 2026-12-10 07:04 | Disjoint convex curves cannot support all planar graphs | CCCG 2025 Question 5: no fixed number of disjoint convex curves supports every planar graph. |
| 40 | Wave 27.8 | ✓ | [25067709](https://doi.org/10.5281/zenodo.25067709) | 2026-12-10 19:08 | Metric geometry from one global medico vertex | For finite K₂,₃-free graphs, one medico vertex gives an isometric hypercube embedding (one of three statements in the record). |
| 46 | Wave 42.2 | ✓ | [25038366](https://doi.org/10.5281/zenodo.25038366) | 2026-12-10 08:00 | Singularity avoidance and infinite mean times for the matrix increment walk | MO 453553: E τ = ∞ for every n; escape probability 1, 0, strictly between 0 and 1 for n = 1, 2, ≥ 3, with effective approximants. |
| 49 | Wave 59.2 | ✓ | [25040500](https://doi.org/10.5281/zenodo.25040500) | 2026-12-10 23:09 | Strict log-concavity of the support coefficients of a nested binomial | MO 468413 first coefficient question: the binomial-basis coefficients of nested binomials are (strictly) log-concave. |
| 119 | Wave 22.7 | – | [25067709](https://doi.org/10.5281/zenodo.25067709) | 2026-12-10 19:08 | Metric geometry from one global medico vertex | Inheritance of a medico vertex by convex subgraphs (same record as Wave 27.8). |
| 140 | Wave 41.6 | – | [25030142](https://doi.org/10.5281/zenodo.25030142) | 2026-12-10 03:11 | Counting words without repeated bigrams: an exact determinant and a Rayleigh deficit law | MO 181224: exact determinant-coefficient formula in exp(O(n log n)) operations, and A(n) ~ 2n(n!)^n. |
| 144 | Wave 45.7 | – | [25026090](https://doi.org/10.5281/zenodo.25026090) | 2026-12-10 00:45 | Three concurrence thresholds for projective cube diagonals | MO 512112: thresholds for concurrent long diagonals of a projective cube. |
| 165 | Wave 34.8 | – | [25030476](https://doi.org/10.5281/zenodo.25030476) | 2026-12-10 03:23 | Ordered projections do not determine the rook polynomial of a convex polyomino | MO 491249: ordered projections do not determine the rook polynomial of a convex polyomino. |
| 168 | Wave 13.2 | – | [25066098](https://doi.org/10.5281/zenodo.25066098) | 2026-12-10 18:27 | Complementary Springer statistics on reverse-complementary permutations | Han–Kitaev–Zhang §7: statistics realising two of the Springer refinements, with joint EGF 1/(cos x − sin y). |
| 176 | Wave 53.5 | – | [25039030](https://doi.org/10.5281/zenodo.25039030) | 2026-12-10 08:05 | Uniform patch finiteness for arbitrary triangle seeds under Ammann–Beenker substitution | MO 516231: uniform finite local complexity for arbitrary allowed triangle seeds under the Ammann–Beenker substitution. PDF compared (12 Dec): same theorem and method (Prop. 1, Thm 2); the record adds Prop. 3 and a Thue–Morse example, the entry adds explicit uniformity over seeds. |
| 201 | Wave 37.2 | – | [25026330](https://doi.org/10.5281/zenodo.25026330) | 2026-12-10 00:47 | A spacing-Laplace bound for the expected multiplicity of longest increasing subsequences | MO 510595: limsup log E M_n / √n ≤ 0.8436. The entry’s bound is 4 − 4 log 2 − 0.16 ≈ 1.067, so the record’s bound is stronger. |
| 215 | Wave 9.1 | – | [25029518](https://doi.org/10.5281/zenodo.25029518) | 2026-12-10 23:13 | A purely formal proof of de Bruijn's Bernoulli identity for inverse series | A purely formal power-series proof of de Bruijn’s inverse-series identity. Compared against the PDF in the entry's review: same theorem and same proof, single version, created after the public release; cited as a later record. |
| 220 | Wave 34.4 | – | [25030156](https://doi.org/10.5281/zenodo.25030156) | 2026-12-10 03:11 | Pointwise signs of odd cosine convolutions under reflection | MO 419169: the odd cosine convolution has the sign of cos θ pointwise, for reflection-invariant measures. |
| 232 | Wave 44.2 | – | [25034121](https://doi.org/10.5281/zenodo.25034121) | 2026-12-10 05:38 | A direct leading-bit formula for ordered XOR tail counts | MO 484868: a direct leading-bit formula for XOR triples of upper binary intervals. |
| 232 | Wave 5.5 | – | [25035390](https://doi.org/10.5281/zenodo.25035390) | 2026-12-10 06:24 | The induced-poset criterion for strict hill-pattern avoidance | Strictness criterion for the Hopkins–Weiler hill-pattern inequality, by two induced configurations. Compared against the PDF in the entry's review: same theorem (Thm 1 of the record, single version), by a different case analysis; the entry carries the notice. |
| 252 | Wave 56.1 | – | [25066846](https://doi.org/10.5281/zenodo.25066846) | 2026-12-10 18:46 | Four record statistics in alternating permutations and flat-pattern avoiders | Joint distribution of four record statistics on alternating permutations, by a transfer construction. |
| 197 | Wave 13.6 | – | [25063799](https://doi.org/10.5281/zenodo.25063799) | 2026-12-10 23:14 | Uniform expansions, shape obstructions and centralizer powers for permutation subset orbits | Bouthat–Tripathi Problem 3: relative error ~ 2^(k−2) n^(−2(k−2)) for fixed k ≥ 3, with expansion. Version 1.1; the first version of this record is earlier (concept 24806652). **Reviewed 12 Dec:** the first version is [24806653](https://doi.org/10.5281/zenodo.24806653), created 2026-12-04 01:20 UTC, and its Theorem 1 already has the sharp rate for every fixed k ≥ 3; the all-orders expansion is only in v1.1. The entry carries the overlap notice for the first version. |

## C. Partial overlap or related result from the same source (10)

| Rank | ID | Reviewed | Zenodo record | Created (UTC) | Record title | What the record's abstract states |
|---:|---|:-:|---|---|---|---|
| 36 | Wave 13.4 | ✓ | [24668448](https://doi.org/10.5281/zenodo.24668448) | 2026-11-30 05:38 | Pop-stack sorting of inversion sequences | Same source (Mansour–Skogman–Smith open questions on pop-stack sorting of inversion sequences); the depth-k statements need a side-by-side comparison. |
| 70 | Wave 16.2 | ✓ | [24808622](https://doi.org/10.5281/zenodo.24808622) | 2026-12-04 02:16 | Conjecture 5 on three prefix reversals | The record treats Conjecture 5 of the same Blanco et al. paper (a different question from the entry’s classification, which is already in Blanco et al. II). |
| 93 | Wave 43.8 | ✓ | [24767679](https://doi.org/10.5281/zenodo.24767679) | 2026-12-03 02:47 | Exact probabilities and a sharp threshold for dice rolls to form a graph degree sequence | The record answers the original MO 518376 question (probability 1/2 from n = 15). The entry is a follow-up with weights; it already says the D6 case is known, without naming this record. |
| 197 | Wave 32.5 | – | [24700783](https://doi.org/10.5281/zenodo.24700783) | 2026-12-01 00:56 | Small-root products and exact growth for 321-avoiding beta combs | The record gives closed formulas and growth for type-β combs; the entry treats the two-level α-comb. Same paper of Defant, different comb type. |
| 201 | Wave 54.2 | – | [24700832](https://doi.org/10.5281/zenodo.24700832) | 2026-12-01 00:57 | Finite order spectra from ordered cyclic actions | The record proves finiteness of order spectra and determines the whole spectrum for 2341. The entry gives order 12 and says the general spectrum is open. |
| 210 | Wave 43.7 | – | [24981967](https://doi.org/10.5281/zenodo.24981967) | 2026-12-08 17:10 | A residue-queue count for parity-preserving pattern avoidance | Same MO question (parity-preserving 321- and 123-avoiders). The record’s algorithm costs O(poly(n)·(9/5)^n); the entry claims O*(φ^n), which is faster. |
| 226 | Wave 18.2 | – | [24914222](https://doi.org/10.5281/zenodo.24914222) | 2026-12-07 04:01 | An absolute factor for equitable colouring of block graphs | The record proves a universal upper bound χ_eq ≤ 32·L(G) for block graphs. Compared against the PDF in the entry's review: not an overlap. The record has the upper bound only; the entry's 4/3 obstruction is not in it. The entry's remark that a universal multiplier is open was out of date and is corrected to credit the record. |
| 228 | Wave 19.3 | – | [24665844](https://doi.org/10.5281/zenodo.24665844) | 2026-11-30 05:38 | A polygon order polytope with a negative Ehrhart coefficient | The record answers the source question (first negative coefficient at the 13-gon); the entry is a self-posed asymptotic follow-up. |
| 232 | Wave 37.8 | – | [25058577](https://doi.org/10.5281/zenodo.25058577) | 2026-12-10 15:21 | A variance obstruction at square-root omission scale for semipermutation polynomials | The record’s variance obstruction for semipermutation polynomials overlaps one of the entry’s three parts. |
| 232 | Wave 12.7 | – | [24807295](https://doi.org/10.5281/zenodo.24807295) | 2026-12-04 01:35 | Gaussian moment certificates for two six-column array recurrences | Same OEIS sequence; the record certifies the Kauers–Koutschan recurrences, the retained entry proves an asymptotic with its first correction; the congruence is earlier public work and no longer counted. |

## Scan across all Zenodo authors by source identifier (11 December 2026)

For every catalog entry, each arXiv number, MathOverflow question number and OEIS number in its
source line was searched on Zenodo across all authors, restricted to records created since
1 September 2026 (197 queries). Six queries returned records.

| Entry | Record | Created | Outcome (abstract level) |
|---|---|---|---|
| Wave 41.6 | 10.5281/zenodo.25030142 | 10 Dec 2026 | Already in the verified table above. |
| Wave 55.7 | 10.5281/zenodo.24768075 | 3 Dec 2026 | Already in table A. |
| Wave 43.8 | 10.5281/zenodo.24767679 | 3 Dec 2026 | Already in the verified table above. |
| Wave 3.8 | 10.5281/zenodo.24805435 (Y. Shmalo) | 4 Dec 2026 | Different problem: an upper bound for dissections of polytopes; it cites the same paper. No overlap. |
| Wave 52.4 | 10.5281/zenodo.24832097, 24817230, 24024946 | 4 Dec, 4 Dec, 7 Nov 2026 | Different problems from the same survey (its Section 6.4 difference question and Problem 10); the entry is on Problem 17. No overlap. |
| Wave 14.7 | 10.5281/zenodo.23569141 (C. Crocker) | 22 Oct 2026 | Different problem: equilateral sets in ℓ_p^n, not in the geodesic torus. No overlap. |

This scan is a weak test. Zenodo's search covers titles and descriptions, not the PDFs, so a
record that does not name the source identifier in its metadata is missed: it did not find
T. Newton's record for Wave 33.1, which a reviewer found by a phrase search. An empty result here
is not evidence that no record exists; the per-entry phrase searches in the reviews are the
stronger check.

## Next steps

1. Compare each record's PDF with the entry (statement, hypotheses, method) and replace this
   abstract-level call by a verified one.
2. For every confirmed row, state the overlap in the entry's prior-work section and in its
   catalog and ranking lines.
3. Ask the original archive for drafting timestamps of the entries in tables A and B.
4. Reviewers of the remaining entries query Zenodo for each entry (already in their instructions).
