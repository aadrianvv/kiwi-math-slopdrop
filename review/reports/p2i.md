---
id: P2i
rank: 203
path: projects/speyer-g-polynomial-and-panzer-n2/exact-tools/README.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — tools built on FSS v2 (Thms 3.6, 3.8, eq. 1.3), Fink–Speyer Thm 9.3 and the valuativity of g; no earlier statement of the identities or the obstruction found
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium (high for line-color, mark obstruction and tree gluing; the two-ray formulas and the disjoint-cap transfer were read for coherence only)
depends_on: FSS arXiv:2411.19521v2 (§1 eq. 1.3, Thm 3.6); Fink–Speyer arXiv:1004.2403 Thm 9.3; proofs/low-rank.md (P2c) for the meaning of the ray test; uses the localization code of checks/verify-quadratic-penultimate-small.py (P2a) in two replays
summary: The line-color identities, the ray-test obstruction and the marked 2-sum transfer are correct and now have bundled replays; the two-ray and cap-transfer identities read coherently; none of the files claims positivity, and the ranking wording is accurate.
---

## Files in the group

The ranking row links `exact-tools/README.md` and describes "two-ray, line-color and interface proof tools … conditional abstract gluing tools". I took the group to be:

* `exact-tools/`: `README.md`, `line-color.md`, `full-two-ray.md`, `two-sweeps.md`, `mark-obstruction.md` (and the new `checks/`);
* `structured-abstract/`: `README.md`, `disjoint-cap-transfer.md`, `marked-tree-gluing.md`. These are the only "abstract gluing tools" in the project and no other ranking row names them. The P2f row ("cocircuit/interface criteria … separate conditional tools") could also be read to include them. If the coordinator assigns them to P2f, sections on them below should move with them.

## 1. Statement reviewed

* **Line-color additivity** (`line-color.md`). $`M`$ connected, $`T`$ a simple rank-two set of $`m\ge3`$ points, $`M_A`$ obtained by replacing the labels of $`T-A`$ by free points of the enlarged line. Then (1) $`g_M=\sum_{a\in T}g_{M_{\{a\}}}-(m-1)g_{M_\varnothing}`$. If $`E-T`$ spans, (2) expresses $`g_M`$ through matroids with at most two line labels. A binary example shows that the "hybrid" differences can be negative, so (1)–(2) do not give positivity.
* **Two-ray geometry** (`full-two-ray.md`, `two-sweeps.md`). For $`F<H`$ proper flats: the projected codimension-one support function of $`c_2(\mathcal S_M^*)`$ along $`\mathbf 1_F`$; the two-flat multiplicity with unrestricted first shift as a sum of Higgs-rank deficits over intermediate slices; and the positive-quadrant multiplicity via two greedy sweeps. An explicit negative subtotal is noted as a geometric distinction, not a negative coefficient.
* **Obstruction** (`mark-obstruction.md`). For each $`t\ge4`$ an explicit simple 3-connected graphic matroid of rank $`9t+2`$, on $`27t`$ edges, at every mark of which there is no real vector $`z`$ of mass $`r+1`$ with $`z(F)\le r_{M\setminus e}(F)`$ on all proper flats $`F`$ of $`M/e`$. The dual test fails as well. This is a statement about a sufficient criterion only. The matroids are graphic, so $`g_M\ge0`$ is known for them (Speyer 2009).
* **Disjoint-cap transfer** (`structured-abstract/disjoint-cap-transfer.md`). For the abstract two-chunk ticket construction, in the pure case or the rank-three distinct-plane case: the rank rule is a matroid; the caps are pairwise disjoint; the indicator identity holds; there is a signed valuation transfer to one-hyperplane matroids $`M_P`$, also on marked faces.
* **Marked tree gluing** (`structured-abstract/marked-tree-gluing.md`). In an iterated 2-sum along a tree, $`\Delta_e(T)=\Delta_e(M_v)\prod_{w\ne v}g_{M_w}/t`$ under explicit loop/coloop hypotheses on the ports in $`M_v\setminus e`$ and $`M_v/e`$.

There is no source question; these are tools. Unconditional: every identity above and the obstruction. Conditional: the tree-gluing *positivity* consequence (it needs the block inequality and nonnegative blocks). The cap transfer is explicitly not a proof that the working drafts' local cap formulas hold. `CORRECTIONS.md` records this as the missing step. The ranking text ("Exact localization formulas, a cubic-method obstruction and conditional abstract gluing tools. Not a general coefficient positivity theorem") is accurate.

**Rank-six quartic and balanced chain.** The parallel reviews found the rank-six quartic (P2g) and the balanced antepenultimate chain (P2h) GAP-OPEN. No result in this group uses either as a premise. I searched every note of the group for links to `rank-six/` or `balanced/` and for the words "quartic", "balanced" and "antepenultimate": there are no such premises. The identities and the obstruction are self-contained, and tree gluing cites only Fink–Speyer Thm 9.3. Nothing here has to be marked conditional on P2g or P2h.

## 2. Correctness

* **Line-color, read in full.** The rank description of $`M_A`$ is a principal extension on $`\mathrm{cl}(T)`$ followed by deletion. I checked these points:
  * only sets $`X+a`$ with $`X`$ of color $`a`$ change rank;
  * the submodular inequality showing that two caps of distinct colors are disjoint;
  * the connectivity of all $`M_A`$, so that all signs agree;
  * the clone-slab bookkeeping that turns (1) into (2).

  A script (below) confirmed (1) and (2) exactly on 828 rank-two sets in all connected matroids with at most seven elements, including sets that are not whole lines and non-simple ambient matroids. It also confirmed them on 60 random binary lines with up to 10 elements, and reproduced the stated example ($`g_M=5t+12t^2+11t^3+3t^4`$, hybrid differences $`(-2,-2,1)`$, $`g_2(M)=12`$).
* **Mark obstruction, read in full and machine-checked.** I recomputed the vertex, edge and rank counts and the identity $`t(r-9)/(t-1)=r+2/(t-1)<r+1\iff t>3`$. I checked the flatness of $`F_i\cup e`$ in the three cases, and that each old edge lies in $`t-1`$ of the $`F_i`$. For the dual reformulation I re-derived $`x=1-z^*`$ from $`r_{K^*}(F)=|F|+r_K(Y)-(r-1)`$, with mass $`r-2`$. I also checked the chunk ranks: at most 4, and exactly 3 for the marked chunk. The "universal primal ray test" is defined only by reference to a note that is not in the repository. I identified it with the real relaxation of the spanning-circuit certificate of `proofs/low-rank.md` (P2c): there the shifted function has value $`r_D(F)-z(F)`$ with $`z=\mathbf 1_{I\cup a}`$ of mass $`r+1`$. I added this pointer to the note. A script verified all cover properties and 3-vertex-connectivity at every mark for $`t=4,5`$.
* **Tree gluing, read in full.** The proof uses the 2-sum base description and Fink–Speyer Thm 9.3. The note wrote the formula with the variable $`z`$ while the project uses $`t`$; I corrected this. A sanity replay checked the single 2-sum step on 19,008 choices with $`|A|+|B|-2\le8`$. The filter in that replay is stronger than the note's hypothesis: it excludes minors with any loop or coloop.
* **Two-ray formulas, read for coherence only.** These are the wall classification (squares, $`U_{2,3}`$ entry triangles, $`U_{1,3}`$ exits with weight 0 by FSS Thm 3.6), the Higgs-rank realisation argument, and the two-sweep bookkeeping. The argument is coherent and the cases listed are exhaustive as stated. I did not recompute any multiplicity; an independent check would need a tropical intersection implementation. The file had lost all backslashes and math delimiters, which left expressions such as "(E=Fsqcup G)". I restored them as inline math without changing content.
* **Disjoint-cap transfer, read for coherence only.** I checked the submodularity case analysis at the level of the listed cases. I checked the "no new vertices" argument: sums of two slacks are nonpositive, and a subset sum changes by at most one along an edge. I checked the genericity/determinant argument for $`M_P`$ in outline. One precision issue: the final marked identity was displayed for the unsigned $`\Delta_e`$, directly after a paragraph saying that the unsigned form needs a parity check. I added a sentence saying that $`\Delta_e`$ is to be read with $`g^\circ`$, or with $`g`$ under that parity condition.

No mathematical error found.

## 3. Edge cases and hypotheses

* Line-color, $`m=3`$: covered by the replay. A label that is never a color cancels, as stated. Formula (2) needs a spanning complement, and the replay checks it only then.
* Obstruction: $`t=4`$ is the first case. At $`t=3`$ the primal bound fails ($`r<10t-1`$ is false).
* Tree gluing: the port hypotheses are needed in **both** minors. The absolute statement needs no mark.
* Cap transfer: repeated-plane groups are excluded, as the README says.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| FSS arXiv:2411.19521v2 §1 eq. (1.2)–(1.3) | signed valuative $`g^\circ`$ | opened (HTML), read the definition; §6 is "Relations in the group of polyhedra" (title checked) |
| FSS v2 Thm 3.6 | unit/zero weights of $`U_{2,3}`$, $`U_{1,3}`$ faces | as read for P2a (p2a.md); not reopened |
| Fink–Speyer arXiv:1004.2403 Thm 9.3 | 2-sum formula | as checked in p2a.md; confirmed numerically here |
| `proofs/low-rank.md` (P2c) | meaning of the primal ray test | read; certificate identified |
| Speyer arXiv:math/0603551 | positivity for $`\mathbb C`$-realizable (graphic) matroids | as in p2a.md |

## 5. Prior work

Queries:
* arXiv listing search (sorted by date), "g-polynomial matroid" and "Speyer matroid polynomial". The newest results are Hasani arXiv:2611.22754 (17 Nov 2026), Gao–Xie arXiv:2609.35550 (28 Sep 2026), Wang arXiv:2609.30597 (24 Sep 2026) and Eur–Fink–Larson arXiv:2510.05207v2 (6 Oct 2026). None of them has line-color, two-ray, cap-transfer or ray-test statements; their abstracts and the earlier reviews' readings were used.
* The arXiv API was rate-limited (HTTP 429) and not used.
* Zenodo API, sort newest and bestmatch: "g-polynomial matroid", "Speyer g-polynomial", "omega invariant matroid", "Speyer conjecture matroid", "line color additivity matroid", "matroid tree gluing 2-sum deletion contraction", "title:Speyer", and the identifiers 2411.19521 and math/0603551. No record on Speyer's $`g`$-polynomial was returned. The only matroid hits are unrelated notes.
* Web search for computations or criteria of this type found nothing beyond FSS, Ferroni, Panzer and the 2026 positivity papers.

Classification **NO-EARLIER-MATCH**: all ingredients are standard or from FSS/Fink–Speyer, and are now credited in the group README. This is a negative search result, not a priority certificate.

## 6. Reproducibility

The notes rely on no computation (`SANITY-ONLY`). None of the four scripts named in the notes is in the repository; this is now stated in each note. I added `exact-tools/checks/` with `REPLAY.md`:

| Command (in `exact-tools/checks/`) | Exit | Time | Output |
|---|---|---|---|
| `python3 -I verify-line-color.py` | 0 | 87 s | ALL CHECKS PASSED (828 sets for (1), 693 for (2), example, 60 random binary lines) |
| `python3 -I verify-mark-obstruction.py` | 0 | 1 s | ALL CHECKS PASSED (t = 4, 5; 108 and 135 marks) |
| `python3 -I verify-marked-tree-gluing.py` | 0 | 75 s | ALL CHECKS PASSED (6,216 choices); with argument 6: 19,008 choices, 241 s, 0 failures |

Not checked by machine: the two-ray multiplicity formulas, the 4,750-flag enumeration, and the cap transfer.

## 7. Changes made

* `c91bcd0` [P2i] Restore stripped inline math in full-two-ray.md
* `64b459f` [P2i] Add sanity replays for line-color, mark obstruction and tree gluing
* `97de031` [P2i] State scope, credit and replay status of the exact tools
* (this report) [P2i] Add review report

## 8. Open gaps and coordinator requests

No open gaps. Requests:

1. **Group membership.** Confirm that `structured-abstract/` belongs to P2i, not P2f. If it belongs to P2f, the P2f reviewer should note the edits made here (signed-$`\Delta_e`$ sentence, $`z\to t`$).
2. **computation-roles.tsv**, row P2i: "⚙️ SANITY-ONLY; bundled replays exact-tools/checks/verify-line-color.py, verify-mark-obstruction.py, verify-marked-tree-gluing.py; scripts cited in the notes are not bundled".
3. **README.md (project top level)**: the bullet text "Optional regression scripts mentioned in older working notes (… `verify_speyer_line_color_additivity.py`, `search_speyer_line_penultimate_remainder.py`, `verify_speyer_cubic_all_marks_both_ray_fail.py` …) were previously run in the private archive and are not bundled here" remains accurate. Optionally append: "Replacement sanity replays for the line-color and obstruction notes are in exact-tools/checks/."
4. **Rank 203** is reasonable for proof tools with no positivity consequence.
