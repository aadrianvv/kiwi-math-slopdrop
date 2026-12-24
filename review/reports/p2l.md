---
id: P2l
rank: 263
path: projects/speyer-g-polynomial-and-panzer-n2/finite/AUDIT.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — no earlier sign computation on these binary domains; Panzer 2025 data set (graphs) and known class theorems (char. 0, paving, split, rank ≤ 3) overlap sub-domains; dense affine sign already credited as implied by Govaerts–Storme/Geelen + FSS + Berget–Fink
replay: PASS
computation_role: THEOREM-CRITICAL
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium (every catalogue except the 17-point rank-seven slice was regenerated with a different nauty build and rescored; that slice was replayed on 1/256 of its generation only, and its count, hash and minima rest on shipped logs)
depends_on: Tutte's wheels-and-whirls theorem; Chun–Mayhew–Oxley counts (cross-check only); Ferroni Delannoy formula (arXiv:2311.01397) with Ferroni–Schröter (arXiv:2208.04893); Fink–Speyer Thm 9.3 and duality/multiplicativity of g; Geelen AAM 2014 Thms 1.1 and 1.4; nauty
summary: The finite domains are stated accurately and their completeness rests on a sound generator; the review regenerated and rescored all catalogues except the 17-point rank-seven slice (one shard in 256 replayed), plus the full dense affine and nonaffine slices, all matching the logs; no result uses the rank-six quartic or the balanced chain.
---

## Files in the group

From the project README ("Finite catalogue audit and replay") and the lead file, the group is the folder `finite/`:

* `AUDIT.md` (lead), and the three notes `speyer-rank-seven-binary-through-seventeen-exact-2026-12-05.md`, `speyer-rank-seven-dense-nonaffine-pentagon-exact-2026-12-05.md`, `speyer-rank-seven-dense-triangle-free-affine-exact-2026-12-05.md`;
* the three replay archives:
  * `speyer-rank-seven-through-sixteen-replay-2026-12-04.zip`, which holds the through-14, through-15 and through-16 notes, the enumerator and scorer, the catalogues 15-5/6/7 and 16-5/6/7, and logs;
  * `speyer-rank-seven-binary-through-seventeen-replay-2026-12-05.zip`, which holds the same programs, 16-6, 16-7 and the 17-point generation and score logs;
  * `speyer-rank-seven-dense-triangle-free-affine-exact-replay-2026-12-05.zip`, which holds the affine generators, the dense scorer and logs;
* `lower-rank-17/` (catalogues 16-5, 17-5, 17-6 and logs) and `nonaffine/` (generators, deduplicator, dense scorer, representatives, logs);
* added in review: `REPLAY.md` and `checks/` (four helper checks).

## 1. Statement reviewed

Here N-R denotes the 3-connected binary matroids of rank R on N elements. Each is listed up to isomorphism by one representation, as a list of column masks.

* **(A) Small binary catalogues.** For every binary matroid on at most 15 elements, and for every binary matroid on 16 or 17 elements of rank at most seven or corank at most seven, every coefficient of $`g_M`$ is nonnegative. The 3-connected slices are checked exactly. Lower connectivity is reduced by loops/coloops ($`g=0`$), parallel and series reduction for connected matroids, multiplicativity, Fink–Speyer's 2-sum rule $`g_{A\oplus_2B}=g_Ag_B/t`$, and duality. The new slice is 17-7: 3,622,591 classes, with minima (24,112,218,218,119,32,0). Rank eight at 16 and ranks eight and nine at 17 are explicitly excluded.
* **(B) Dense affine slice.** Every simple triangle-free binary rank-seven matroid on 50–64 elements has nonnegative (in fact positive) coefficients. There are 696 classes. A Fourier argument puts every such matroid inside AG(6,2) once $`n\ge43`$.
* **(C) Dense nonaffine slice.** Every simple nonaffine triangle-free binary rank-seven matroid on 35–40 elements has strictly positive coefficients. There are 28 classes, and none exist above 40 by Geelen's Theorem 1.4.
* **Attribution remarks in `AUDIT.md`.** Three nonaffine representatives and one 17-point witness lie outside the FSS flat test and the split/characteristic-zero criteria. The dense affine sign already follows from older theorems.

**Domains not covered**, and not claimed: triangle-free rank seven on 18–34 points; affine triangle-free on 35–49 points; rank seven on more than 17 points in general; nonbinary matroids. The files never extrapolate. The ranking text ("Exact checks on the explicitly stated rank-seven binary domains, with audit and attribution; no extrapolation to all matroids") is accurate. One point deserves a sentence there: (A) also covers all binary matroids through 15 elements, and ranks five and six at 16 and 17.

**Rank-six quartic and balanced chain.** No result here uses the rank-six quartic (P2g, GAP-OPEN) or the balanced antepenultimate chain (P2h, GAP-OPEN) as a premise. The catalogues are direct computations; the reductions use only published identities. Conversely, `CORRECTIONS.md` already says that these catalogues are not certificates for the rank-six or balanced statements. P2j uses (A) for its three-common-triangle case below 17 points.

## 2. Correctness

**Completeness of the enumeration (read in full).**
* `enumerate_speyer_small_binary_catalogue.cpp` starts from wheels. It takes every simple same-rank extension of each rank-R parent, and the dual of every simple extension of the dual of each rank-(R−1) parent.
  * Simple span-preserving extensions and coextensions of 3-connected matroids are 3-connected.
  * Tutte's wheels-and-whirls theorem gives the converse, since binary matroids have no whirls.
  * The scorer's `only-three-connected` filter accepted all 281,225 matroids of the replayed 17-7 shard, an empirical check of the first point.
* Canonical keys.
  * The colored element/circuit incidence graph is canonized by nauty. Elements are pre-sorted by circuit-length fingerprints, which are isomorphism invariants.
  * The representation is then normalized on the greedy basis in canonical order. Binary matroids are uniquely representable, so equal keys hold exactly for isomorphic matroids.
  * The fingerprint array has 16 entries, indexed by circuit length. Circuits have at most 8 elements at rank at most 7, so the array is never overrun.
* Completeness is therefore established by Tutte's theorem and the generator. It is not assumed from an external database. The Chun–Mayhew–Oxley counts through 15 (arXiv:1501.00327v6, Table; opened earlier) are an independent cross-check, and were reproduced.

**Replayed generation.** I built nauty 2.8.8, a different version from the notes' 2.9.3, so canonical labels differ, and compared catalogues as sets of isomorphism classes.
* From wheels I regenerated all sizes 6–15: the counts match CMO, and 15-5, 15-6 and 15-7 equal the zipped files as class sets.
* 16-5 and 16-6: identical class sets.
* 16-7: all six generation shards were replayed. Their output counts equal the six candidate totals in the zipped note. Shard 0 is contained in the zipped 16-7 class set. The union of the six shards was not compared with the zipped file: I stopped that last step when the coordinator asked me to wrap up.
* 17-5 and 17-6: identical class sets. 17-6 was replayed in three shards after a single run hit the ten-minute cap.
* 17-7: only shard 0 of 256 was replayed (281,225 classes). The full generation and scoring would take several hours on one core. The 171 MB list is not bundled, so the count 3,622,591, the SHA-256 `172cc831…` and the minima were not reproduced. The shipped generation and score logs sum to 3,622,591 tested with the stated minima (checked earlier).

**Scorers (read in full; independently cross-checked).**
* The small scorer enumerates the proper cyclic flats of a binary representation as spans whose points are covered by contained circuits. It evaluates Ferroni's signed Delannoy-word chain sum with bit-parallel intersections.
* I compared it with the project's torus-localization computer (`checks/verify-quadratic-penultimate-small.py`, P2a) on 220 random simple connected binary matroids of rank 2–6 on at most 10 elements: no mismatch.
* Further checks:
  * it gives identical vectors for all 10,035 matroids in 14-7 and their duals;
  * $`g(-1)=-1`$ for 6,000 rank-7 vectors at 16 and 17 points;
  * $`g_1=\beta`$, with $`\beta`$ from the rank function, on 108 of them.
* The dense scorer uses a different implementation: subspace lattice, hyperplane cyclicity test, path DP. I read it, including its chain-key encoding, which fits in 64 bits because a five-flat chain starts with a 3-point line. It agrees with the small scorer in all seven degrees on 30 matroids in 17-7.

**Dense affine slice (read in full).**
* The Fourier argument is correct. From $`\sum_\gamma\widehat f(\gamma)^3=0`$ one gets a character with negative halfspace of more than 32 points, which forces the matroid into the other affine hyperplane for $`n\ge43`$.
* Every subset of AG(6,2) is triangle-free.
* The canonical augmentation is McKay's: orbit representatives, plus a canonical-deletion test. I regenerated it byte-identically, giving 1, 1, 1, 2, 2, 4, 6, 11, 15, 29, 46, 92, 160, 325 classes. The independent covering-list check agrees through 10 omitted points.
* All 105 size/degree score lines match the logs.

**Dense nonaffine slice (read in full).**
* Geelen (AAM 2014) is cited correctly. Thm 1.1 with $`k=7`$, $`r=7`$: a simple rank-7 binary matroid without 3- or 5-circuits and with more than $`\tfrac{7}{64}2^7=14`$ points is affine, so a 5-circuit exists. Thm 1.4: triangle-free with more than $`\tfrac5{16}2^7=40`$ points implies affine.
* The coset argument is correct:
  * the slice in $`U`$ is exactly $`F`$;
  * a coset slice is triangle-free if and only if no difference lies in $`F`$, with maximum size 5, attained only by the translates of $`F`$ (asserted in the script);
  * cross-coset triangles occur only along the seven lines of PG(2,2). I checked that the generator imposes each line's sumset condition exactly once.
* The counting is correct: 5+5+6·4 = 34 and 5+3·5+4·3 = 32. So does the shear normalization of three basis slices.
* Replays:
  * generation and deduplication reproduce `gen.log` and the six canonical files byte-identically, and the greedy variant gives the same classes;
  * all 28 representatives are simple, of rank 7, triangle-free and nonaffine;
  * all 42 score lines (196 coefficients) match;
  * these matroids are connected, since a disconnected simple triangle-free binary rank-7 matroid has at most 33 points.

**Not checked.**
* The FSS-flat, split-flacet and Fano-minor claims about the three nonaffine exceptions and the 17-point witness (AUDIT.md paragraphs 3–4). I reproduced only the witness's coefficient vector.
* The second-difference mode.
* The Bouyuklieva–Bouyukliev–Özbudak table remark: I read the abstract only, which concerns codes with prescribed hull dimension.

**Inconsistency noted, not repaired.** The zipped through-15 note calls the second-difference test a "sample of 600" parents. The zipped through-16 note reports the complete 14-point catalogue: 83,032 eligible deletions. The bundled logs (`second14-in-00…03`, 10,035 parents, 83,032 tested) support the latter. This concerns a side remark inside a zip, so I left the zip unchanged.

No mathematical error found.

## 3. Edge cases and hypotheses

* Reduction to 3-connected slices: a 2-sum factor of a rank-7 matroid on 17 elements has at most 16 elements and rank at most 7, so it lies in the covered range. The rank-8 and rank-9 slices at 17 are correctly excluded, since their 2-sum factors could be 16-element rank-8 matroids.
* Non-simple inputs: a parallel class that is a whole component contributes a factor $`g=t`$, and the reduction handles it by multiplicativity, not by simplification. The notes use "parallel and series reduction" only for connected matroids.
* The degree bound $`\deg g\le\min(r,n-r)`$, used by both scorers, is standard.
* Simple binary matroids of rank at most 4 have at most 15 points, so the 16- and 17-point rank-at-most-4 slices are empty, as stated.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Tutte, wheels and whirls; CMO arXiv:1501.00327v6 §4.1 and table | completeness; count cross-check | CMO opened, table read (n = 14: 10,035; n = 15: 140 / 10,012 / 81,218) |
| Ferroni arXiv:2311.01397 (Delannoy formula); Ferroni–Schröter arXiv:2208.04893 | scorer formula | Ferroni opened, §5 text on the implementation read; formula itself validated numerically, not re-derived |
| Fink–Speyer arXiv:1004.2403 Thm 9.3 | 2-sum reduction | read in P2i review |
| Geelen AAM 59 (2014) Thms 1.1, 1.4 | nonaffine existence of a pentagon; upper size 40 | opened (author PDF), statements read |
| Govaerts–Storme; FSS v2; Berget–Fink Thm E | AUDIT's credit that the dense affine sign is implied | statements as summarized by earlier reviews; the argument in AUDIT was checked |
| McKay, orderly/canonical augmentation | affine generator | standard; not reopened |
| Bouyuklieva–Bouyukliev–Özbudak arXiv:2402.01255v2 | AUDIT's remark on code tables | abstract only (v1 2 Feb 2024, v2 25 Jul 2025) |

## 5. Prior work

Queries:
* web: "Speyer g-polynomial nonnegativity computational verification binary matroids small rank"; "g-polynomial matroid coefficients computed all matroids 10 elements OR binary matroids"; "Speyer's g-polynomial binary matroids rank seven nonnegative coefficients 2026"; MathOverflow-targeted "Speyer g-polynomial … computer check small matroids"; a "nine elements" phrase query;
* Zenodo API `q="Speyer" AND matroid`, which returned 0 records;
* the arXiv listings already searched for P2i and P2j.

Closest works:
* **Panzer, arXiv:2506.18788v1** (23 Jun 2025, 15:58:12 UTC). It computes $`g`$ for about 3.29 million graphs: all simple biconnected graphs of minimum degree 3 with fewer than 10 vertices or fewer than 22 edges. That covers every 3-connected graphic or cographic member of the P2l catalogues, but no non-graphic binary matroid. Signs there were known anyway (Speyer 2009, characteristic zero).
* **Ferroni, arXiv:2311.01397** (2 Nov 2023): "This can be used to compute within some minutes the g-polynomial of all matroids up to 9 elements". The paper states no sign check over all of them.
* **Class theorems covering sub-domains:**
  * Speyer 2009 (characteristic zero, hence all regular matroids);
  * rank at most three;
  * Ferroni–Schröter (sparse paving);
  * Wang arXiv:2609.30597 (paving; 24 Sep 2026);
  * Gao–Xie arXiv:2609.35550 (split; 28 Sep 2026).

Classification: **NO-EARLIER-MATCH**. No earlier record computes the sign on these binary domains. The genuinely new sign information is confined to binary matroids with an $`F_7`$ or $`F_7^*`$ minor that are neither paving nor split. `AUDIT.md` already credits:
* the generation method (CMO, McKay);
* that dense affine nonnegativity is implied by older theorems.

I added the sub-domain overlaps above to `AUDIT.md`. Nothing dated 2 to 10 Dec 2026 was found.

## 6. Reproducibility

Full table with commands, exit codes and times: `finite/REPLAY.md`. Summary:
* **Generation.**
  * Wheels → 15: 162 s.
  * 16-5: 6 s. 16-6: 158 s.
  * 16-7: six shards of 238–256 s each. The totals 538,888, 539,021, 538,179, 539,020, 538,841 and 538,542 equal the note's figures. Shard 0's classes all lie in the zipped 16-7 file.
  * 17-5: 4 s. 17-6: three shards, 706 s in total.
  * 17-7: shard 0/256 only, 60 s.
  * Affine: 2 s, plus the covering list in 24 s. Nonaffine: under 1 s.
* **Scoring.**
  * All regenerated catalogues 6–15 (106,339 matroids): 33 s.
  * 15-5 … 17-6: at most 27 s each.
  * 15-7: 22 s. 16-7: 290 s.
  * 17-7 shard: 327 s.
  * Marked mode 14-7 / 15-7: 23 s / 317 s.
  * Affine 105 checks: 142 s. Nonaffine 42 runs: 17 s.

All runs exited 0 and matched the shipped logs and stated minima, except the single 17-6 run, which was killed at the 600 s cap and then replaced by shards.

* **Not completed:**
  * full 17-7 generation and scoring;
  * the set comparison of the union of the six regenerated 16-7 shards with the zipped 16-7 file. I stopped it unfinished at the coordinator's request. The zipped 16-7 file itself was rescored in full, and it has 568,593 distinct classes under my key tool;
  * the 17-7 hash, because its file is not bundled;
  * the second-difference mode;
  * the unbundled "independent Python evaluator" of AUDIT.md. In its place I used the localization cross-check, the duality check, the $`g(-1)`$ and $`\beta`$ checks, and the reproduced witness vectors. This answers ARCHIVE-REQUESTS §F item 19 as far as the repository allows: the vectors are named in AUDIT.md, but the script that produced them is not in the repository.

Added: `finite/REPLAY.md`, plus `finite/checks/` with `catalogue-keys.cpp`, `crossvalidate-small-scorer.py`, `check-beta-and-minus-one.py` and `check-nonaffine-reps.py`.

## 7. Changes made

See `git log` for this group, commits prefixed `[P2l]`:
* `finite/` notes and audit: campaign header lines, corrected file paths in the nonaffine note, and a prior-work paragraph in `AUDIT.md`;
* `finite/REPLAY.md` and `finite/checks/`;
* this report.

## 8. Open gaps and coordinator requests

No mathematical gaps. Requests:

1. **Full 17-7 replay.** The count 3,622,591, the SHA-256 `172cc831…` and the minima of the 17-point rank-seven slice are supported only by shipped logs and a 1/256 replay. If an exact archive replay is wanted, it needs a few CPU-hours: generation with 16 shards, then scoring. Alternatively, the 171 MB list (ARCHIVE-REQUESTS §F) would allow at least the hash check.
2. **ARCHIVE-REQUESTS.md §F item 19** ("independently replayed representative vectors"): the vectors are those named in AUDIT.md, and the Python evaluator is not in the repository. The review reproduced every named vector with the bundled scorers, cross-validated against torus localization; see finite/REPLAY.md. Suggested resolution text: "Answered by the review (12 Dec 2026): the vectors are named in finite/AUDIT.md; the evaluator script is not bundled; the review reproduced them with the bundled scorers and cross-checked the scorer against localization (finite/REPLAY.md)."
3. **ARCHIVE-REQUESTS.md row P2** (nonaffine enumerators fail with IndexError): resolved. The scripts need a lower bound and an output directory (`… 35 OUTDIR`), now documented in the nonaffine note and finite/REPLAY.md.
4. **VERIFICATION.md** bullet "independently replayed representative vectors": optionally append "; a 2026-12 review regenerated and rescored every catalogue except the 17-point rank-seven slice (see finite/REPLAY.md)".
5. **computation-roles.tsv**, row P2l: "THEOREM-CRITICAL; replayed in review except the full 17-point rank-seven slice (1/256 shard only); see finite/REPLAY.md".
6. **RANKING.md row 263 P2l**: the blurb is accurate. Optionally replace it by "Exact checks on the explicitly stated binary domains: all binary matroids through 15 elements, rank or corank at most seven at 16 and 17 elements, and the dense triangle-free rank-seven slices; with audit and attribution; no extrapolation to all matroids". Rank 263 is reasonable: the new sign information is limited to finite binary domains, and much of that is covered by known class theorems.
