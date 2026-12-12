---
id: P2j
rank: 203
path: projects/speyer-g-polynomial-and-panzer-n2/rank-seven-conditional/README.md
date: 2026-12-12
verdict: SCOPE-CHANGED
correctness_basis: targeted read
scope_change: theorem stated for simple binary rank-seven matroids; a non-simple input with a parallel-class component reduces to a rank-six binary quartic and is claimed only where that quartic is known (corank at most five, or at most 17 elements via the finite catalogue)
prior_work: NO-EARLIER-MATCH — overlaps only with general criteria (FSS v2 Thm 1.5 plus Berget–Fink, split and paving results) and with the project's own finite catalogue
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: low (the proof chain of about 1,000 lines of working notes was read for coherence only in part)
depends_on: P2b (rank-six quintic for the marked contraction), P2c (ranks at most five), P2l (finite binary catalogue for the three-common-triangle case below 17 points), Berget–Fink Thm E, FSS v2 Thm 3.8 and Lemma 4.1 (v2 sign), FSS v2 §12, Fink–Speyer Thm 9.3; P2g only for the excluded non-simple case
summary: The rank-seven binary quintic theorem silently covered non-simple matroids, whose disconnected case needs the proposed rank-six quartic; it is now stated for simple matroids, its outside dependencies are listed, all 40 shore-check scripts were replayed (37 pass, 3 fail as documented), and the proof chain itself was read only for coherence.
---

## Files in the group

`rank-seven-conditional/README.md` and the 26 notes in that folder (dated 3–5 December 2026), together with the 40 scripts in `rank-seven-conditional/shore-checks/` and the new `shore-checks/REPLAY.md`. The README's proof order uses these notes:

* triangle-free reduction and triangle-free unbounded;
* independent-terminal aggregate geometry and low-score flag expansion;
* single-triangle: complete, marked reduction, pair isolation, three-cube obstruction, cube compensation, hub compensation;
* shared two triangles: complete, common-mark localization, two-series-pairs receivers, no-four at common mark;
* disjoint two triangles: complete, preferred cocircuit, no-four at mark;
* three common triangles: complete, linear residual, no-four;
* the auxiliary lemmas: high-score coloop, lowest singleton, low series class, balanced-pair insertion, series-pair one slack.

`speyer-omega-deletion-monotonicity-and-mixed-flags-2026-12-03.md` is in the folder but not in the README's proof order.

## 1. Statement reviewed

**As shipped (README):** for a binary rank-seven matroid $`P`$, $`g_5(P)\ge0`$ if $`P`$ has at most two triangles, or exactly three triangles sharing an element. There is no bound on size and no condition on 4-circuits.

**What the notes prove:** the same statement for **simple** $`P`$. The "complete" notes say "simple" explicitly. Single-triangle: "every simple rank-seven binary matroid with at most one triangle". Disjoint: "simple binary rank-seven matroids with at most two triangles". Three-common: "a simple binary rank-seven matroid". Each marked theorem is proved for 3-connected $`P`$ and extended to simple $`P`$ by the sum reductions. The README's step 1 also uses simplicity: "positive-rank simple coloopless components have rank at least two".

**Scope problem found.** Let $`P=U_{1,k}\oplus N`$ with $`k\ge2`$, where $`N`$ is binary of rank six with the same triangle pattern. Such a $`P`$ is a binary rank-seven matroid in the class, and multiplicativity gives $`g_5(P)=g_1(U_{1,k})g_4(N)=g_4(N)`$. That is the rank-six quartic for binary $`N`$. It is known only in these cases:
* corank of $`N`$ at most five (top or nominal penultimate);
* $`N`$ with at most 17 elements, via the finite catalogue (P2l).

Otherwise only the **proposed** rank-six quartic (P2g, not cleared) covers it. The README's advice to "simplify parallel classes before counting triangles" is right for connected $`P`$, since parallel extension of a connected matroid preserves $`g`$. It is wrong for a disconnected $`P`$ with a parallel-class component: simplifying turns that component into a coloop, which makes $`g`$ zero, while $`g_P=t\,g_N`$. I restated the theorem for simple $`P`$ and added a scope paragraph that explains exactly which non-simple inputs are still covered. Hence SCOPE-CHANGED. The ranking text ("Restricted classes, local reductions and conditional branches as itemized in the packet; unrestricted rank seven is not claimed") stays accurate.

**Unconditional versus conditional.** For simple $`P`$ the theorem is unconditional modulo:
* the cleared project results P2b and P2c;
* the published Berget–Fink and FSS v2 results;
* the finite binary catalogue (P2l) for the three-common-triangle case below 17 points. That catalogue is a computation; see p2l.md for what was replayed.

**Rank-six quartic and balanced chain.** The parallel reviews found the rank-six quartic (P2g) and the balanced antepenultimate chain (P2h) GAP-OPEN. The restated theorem for simple $`P`$ uses neither as a premise. Its lower-rank input is the rank-six *quintic* (top or nominal penultimate coefficient, via P2b and Berget–Fink), not the quartic. I searched every note in the folder for links to `rank-six/` or `balanced/`: none is a premise. "Antepenultimate" appears only in two remarks, in the independent-terminal aggregate and the low-score flag expansion notes. Each remark records a by-product in a stated class and is not used by any theorem in the proof order. The one place the quartic would enter is the non-simple disconnected case $`U_{1,k}\oplus N`$ above. That case is outside the restated theorem and remains conditional on P2g for $`N`$ of corank at least six with more than 17 elements. I reworded the README scope paragraph to say that P2g was found GAP-OPEN.

The individual notes that are only sufficient criteria ("preferred cocircuit", "no-four" variants, "pair isolation", "cube compensation" under an ordering hypothesis) state their hypotheses in their headers. I checked each header. Each such criterion is either superseded by the corresponding "complete" note, or used inside it only under its stated hypothesis.

## 2. Correctness

* **Read in full:**
  * the README;
  * the triangle-free reduction (I re-derived the profile analysis and the claim that a rank-four triangle-free binary set of at least six points is affine) and the triangle-free unbounded note (double attachment, the two receiver types, no reuse);
  * the single-triangle complete note (choice of mark, the three-highest argument, lower connectivity);
  * the three-common-triangles complete note;
  * the shared-two-triangle complete note.

  In all of these I checked that each step follows from the cited lemma as stated, and that the case lists match the cited classifications.
* **Read for coherence only:** the remaining notes (headers, statements and cross-references; every internal link resolves). I did **not** referee the tropical-geometry lemmas line by line: aggregate receiver geometry, low-score expansion, low-series receivers, balanced-pair insertion. These carry the weight of the argument. An error in them would propagate to every triangle case.
* **Reduction step:**
  * Disconnected simple $`P`$: component ranks are at least 2 and sum to 7, so all ranks are at most 5 and P2c applies.
  * 2-sum factors: ranks sum to 8. For ranks (2, 6), a rank-two binary connected factor has $`g=t`$, so only $`g_5`$ of the rank-six factor is needed. That is P2b or the top coefficient, not the quartic. Other rank splits are covered by P2c.
  * Marked step: $`P\setminus p`$ is simple with fewer triangles (induction), and $`P/p`$ has rank six. Its $`g_5`$ is the top coefficient (corank 5), the nominal penultimate (corank at least 6, P2b), or zero.

  All correct for simple $`P`$.
* The phrase "rank-six quintic draft" in the notes refers to the cleared P2b result plus Berget–Fink. I made this explicit in the README.

No mathematical error found in what I read. Confidence is low only because most of the chain was not refereed line by line.

## 3. Edge cases and hypotheses

* Non-simple inputs: see §1, now excluded or conditioned.
* Small $`n`$: the shared case handles $`n\le12`$ by the rank/degree observation. Three-common below 17 points uses the finite catalogue.
* The README says "the small remaining exception is verified finitely" in step 4. The shared note itself handles the $`n=13`$ single-exterior case by a score choice and $`n\le12`$ by a degree bound, not by a finite run. This is a wording difference, not a gap.
* The assertion failure of `explore_speyer_two_triangles_first_attachment.py` happens on a 2-separated input (see ARCHIVE-RESPONSES), outside the 3-connected hypothesis.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| `proofs/penultimate.md` (P2b), Berget–Fink arXiv:2412.11759 Thm E | rank-six quintic of $`P/p`$ | VERIFIED in p2b.md; identified here |
| `proofs/low-rank.md` (P2c) | ranks at most five in reductions | VERIFIED in p2c.md |
| FSS arXiv:2411.19521v2 Thm 3.8, Lemma 4.1 (v2 sign), §12 | flag expansion, strictly balanced tops | as opened in p2a/p2k; not reopened |
| Fink–Speyer arXiv:1004.2403 Thm 9.3 | 2-sum rule | as in p2a.md |
| `finite/` catalogue (P2l) | three-common case below 17 points | see p2l.md |
| `rank-six/` (P2g, proposed) | only for the excluded non-simple case | not used after the restatement |

## 5. Prior work

* **Queries:** the arXiv listing searches and Zenodo queries of p2i.md, plus Zenodo "binary matroid rank seven quintic" and "Speyer positivity binary", and a web search for g-polynomial computations or positivity results on binary matroids.
* **Results:** the arXiv results (newest: Hasani 17 Nov 2026; Gao–Xie 28 Sep 2026; Wang 24 Sep 2026) contain no binary or rank-seven statement. Zenodo returned no record on Speyer's $`g`$. The web search found no prior binary-matroid result: Speyer's realizable case does not apply to binary non-$`\mathbb C`$-realizable matroids.
* **Overlaps** (already recorded in PRIORITY.md):
  * matroids meeting the corrected FSS v2 Theorem 1.5 criterion (with $`\omega\ge0`$) get all coefficients;
  * paving and split results;
  * $`\mathbb C`$-realizable (e.g. regular) binary matroids;
  * the project's own finite catalogue.

  PRIORITY.md gives witnesses outside these criteria.

**Classification: NO-EARLIER-MATCH.** This is a negative search result, not a priority certificate.

## 6. Reproducibility

* **Role of computation.** The general proof uses no computation for $`n\ge17`$, except that the three-common case below 17 points rests on the finite catalogue (THEOREM-CRITICAL, reviewed under P2l). The shore-check scripts are sanity and exploration only. Hence MIXED.
* **Command.** For every script, `python3 <script> < /dev/null` in `shore-checks/`, sequentially, one core, 600 s cap. The table with exit status, time and last line is in `shore-checks/REPLAY.md`.
* **Results.**
  * 37 of 40 exit 0, including the five short replays the README suggests. The slowest was `verify_speyer_shared_two_triangle_quintic_geometry.py` at 140 s; it timed out at 150 s in the earlier baseline.
  * Three exit 1, as documented in the replay table: two scripts need a JSON input that is not bundled, and one assertion fires on a non-3-connected input.
  * Outputs match the numbers quoted in the notes: the cube fixture `[12, 7, 7, 5, 2]`, and the 16-point affine-cube residual 591,584 / 228 / (244, 150, 28).
* **Not bundled.** Several cited checkers: the three-ray checker, the 24-point witness search, and the companion verifiers in some notes.

## 7. Changes made

* `8998c35` [P2j] Restrict the rank-seven quintic theorem to simple matroids and record dependencies
* (this report) [P2j] Add review report

## 8. Open gaps and coordinator requests

No open gap in the restated theorem. Requests:

1. **RANKING.md row 203 P2j** — replace "Restricted classes, local reductions and conditional branches as itemized in the packet; unrestricted rank seven is not claimed." by: "Simple binary rank-seven matroids with at most two triangles or three concurrent triangles, any size; uses the finite catalogue below 17 points; non-simple inputs only where the rank-six quartic is known; unrestricted rank seven is not claimed."
2. **Project README.md** (link line "Rank-seven binary quintic, specified triangle patterns"): no change needed.
3. **CORRECTIONS.md**, row "Binary rank-seven quintic and finite catalogues": append "The quintic theorem is for simple matroids; a disconnected input with a parallel-class component reduces to a rank-six quartic (verification campaign, 2026-12)."
4. **computation-roles.tsv** P2j: "⚙️ MIXED; general proof uses the finite catalogue (P2l) below 17 points; shore-checks are sanity/exploratory, 37 of 40 run, see rank-seven-conditional/shore-checks/REPLAY.md".
5. **ARCHIVE-REQUESTS** (rows for the two JSON-input scripts): still open; no sample input is bundled.
6. **Rank 203** is reasonable: a size-unbounded but narrow class, resting on a long chain of working notes that has had no independent line-by-line review.
