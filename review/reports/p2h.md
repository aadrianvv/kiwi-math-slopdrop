---
id: P2h
rank: 203
path: projects/speyer-g-polynomial-and-panzer-n2/balanced/README.md
date: 2026-12-12
verdict: GAP-OPEN
correctness_basis: targeted read
scope_change: none to the theorem (already labelled proposed). The README now lists which steps are unchecked, and notes that dense-cuts.md proposes a further theorem for unequal rank and corank.
prior_work: NO-EARLIER-MATCH. The closest results are FSS v2 §12 (balanced top coefficient) and Thm 1.5; Gao–Xie (split matroids, 28 Sep 2026); Wang (paving matroids, 24 Sep 2026); Speyer 2009 (characteristic-0 representable matroids).
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 1
confidence: medium for the status assessment. The local proof steps of both branches were read for structure only, not line by line.
depends_on: P2b (nominal penultimate and inputs/ray-and-full-loss-cut, specialization, receiver-lifting, boolean-lifted-cells); P2k (crowding bound at i = c−2); Berget–Fink Thm E; FSS v2 Thm 3.8 and Lemma 4.1 (signed flag formula); Ferroni arXiv:2311.01397 (Delannoy words); Fink–Speyer (direct sums and 2-sums)
summary: The files present a complete two-branch proof that [t^{r−2}]g_M ≥ 0 when rank = corank = r ≥ 3. The project correctly labels it "proposed; not independently cleared". The connectivity reduction, the branch dichotomy and the dense-set structure are correct. The final Branch B inequality passed every numerical test. The geometric and word-count lemmas of both branches have not been independently checked; this is the open gap. The ranking blurb's "No theorem for all balanced matroids is claimed" is inaccurate: that theorem is exactly what is proposed.
---

## 1. Statement reviewed

**Files in the group.** All files are in `balanced/`:
* `README.md` (lead file)
* `AUDIT.md`
* `two-bases.md`
* `deficit-two-packets.md`
* `deficit-one-packets.md`
* `connected-prefix-lifts.md`
* `two-sweeps.md`
* `first-line-slices.md`
* `dense-cuts.md`
* `dense-word-lemmas.md`
* `inner-deletion.md`

The group also has one bundled check, `checks/verify-balanced-novelty-witness.py`.

**Inputs from other groups.** The group relies on:
* `proofs/penultimate.md` and `inputs/*` (P2b);
* `proofs/crowding.md` (P2k).

**Proposed theorem.** For every matroid $`M`$ with rank $`r\ge3`$ and corank $`r`$, $`[t^{r-2}]g_M(t)\ge0`$. This uses the FSS normalisation, as in P2a–P2c.

The proof has three parts.
* **Reduction.** Duality is not needed because $`M`$ is balanced. Direct sums and 2-sums reduce to a 3-connected matroid.
* **Branch A.** If $`M`$ is a union of two disjoint bases (equivalently, nonnegative deficit $`2r(X)-|X|`$ everywhere), the two-ray flag formula is applied with superincreasing displacements. The deficit-two and deficit-one packet formulas and the debt-lifting argument then finish the branch.
* **Branch B.** Otherwise, a minimal dense set $`T`$ ($`|T|=2q+1`$, rank $`q`$) gives $`4g_i(M)\ge\sum_{x\in T}g_i(M-x)\ge0`$ with $`i=r-2`$. Here $`g_i(M-x)\ge0`$ is the nominal penultimate coefficient of the deletion (P2b).

`dense-cuts.md` also states a **further proposed theorem.** If $`M`$ is 3-connected with corank $`3\le c\le r`$ and has a positively crowded proper subset, then $`g_{c-2}(M)\ge0`$. This covers unequal rank and corank. The ranking row and CORRECTIONS.md do not mention it.

**What is proved, what is proposed, what is a plan:**
* **Proved, by inputs reviewed elsewhere:**
  * top coefficients (Berget–Fink Thm E);
  * the nominal penultimate coefficient (P2b);
  * crowding vanishing at $`i=c-2`$ (P2k).
* **Correct, checked here (§2):**
  * the connectivity reduction;
  * the branch dichotomy;
  * the structure of a minimal dense set;
  * the case analysis of the local comparison $`4A\ge\sum A_x`$ (dense-word-lemmas, last section). I read this at the level of its case split and tested it numerically.
* **Proposed, not independently checked:**
  * the two-ray multiplicity formulas (`two-sweeps.md`, `first-line-slices.md`);
  * the packet cancellations (`deficit-two-packets.md`, `deficit-one-packets.md`);
  * the debt assignment and receiver lifting (`two-bases.md`, `connected-prefix-lifts.md`);
  * the Branch B word identities: proper-join factorization, spanning-join counts, inner-deletion identities (I) and (II), and $`W_2\le0`$.

  These are what the project calls the "local specialization steps".
* **Conditional and superseded:** `connected-prefix-lifts.md` proves Branch A under the extra hypothesis that $`M/F`$ is connected for every relevant tight flat. `two-bases.md` removes this hypothesis.

**Wording check:**
* **Accurate.** The project README ("**Proposed:** nominal antepenultimate nonnegativity for balanced matroids"), CORRECTIONS.md ("Proposed; full argument not independently cleared") and VERIFICATION.md ("pending specialist review of its local specialization steps").
* **Inaccurate.** The ranking row says "No theorem for all balanced matroids is claimed". The README does propose exactly that theorem, for all balanced matroids. What is true is that the theorem is not cleared.
* **Overclaims inside the group.** Inside the group, the README body ("This covers the other branch and proves the theorem") and AUDIT.md ("found no invalid step"; readers should ignore "the intermediate drafts' obsolete open-status sentences") read as a clearance. Both files now carry a campaign header saying that this is the drafts' own claim. The README now has a "Status of each part" section that lists the unchecked steps.

## 2. Correctness

**Read in full:**
* `README.md`
* `AUDIT.md`
* `dense-cuts.md`
* `dense-word-lemmas.md`
* `inner-deletion.md`

**Read for structure and dependencies only:**
* `two-bases.md`
* `deficit-one-packets.md` and `deficit-two-packets.md` (§1 and statements)
* `two-sweeps.md`, `first-line-slices.md` and `connected-prefix-lifts.md` (first sections)

**Checked by hand:**
* **Reduction.**
  * For a direct sum, $`\sum r_j=\sum c_j=r`$.
  * For a 2-sum, $`\sum r_j=\sum c_j=r+1`$, and $`g=g_1g_2/t`$.
  * Since $`\sum_j(r_j-c_j)=0`$, a nonzero imbalance gives $`\sum|r_j-c_j|\ge2`$. Then $`\sum\min(r_j,c_j)\le\sum r_j-1`$, so the target degree uses only factor coefficients at the top or penultimate degree of each factor's $`\min(r_j,c_j)`$. These are nonnegative by Berget–Fink and duality, and by P2b.
  * In the all-balanced case the target uses one factor's antepenultimate coefficient (induction) or two penultimate coefficients.
  * Connected and not a 2-sum gives 3-connected.
* **Dichotomy.** On $`2r`$ elements, two disjoint bases exist if and only if $`|X|\le2r(X)`$ for all $`X`$ (matroid union theorem).
* **Dense set structure.** Suppose the minimal deficit is $`-1`$, and let $`T`$ be minimal with deficit $`-1`$. Then $`T`$ is cyclic: a coloop of $`M|T`$ could be removed to give a smaller deficit $`-1`$ set. $`T`$ is a flat: a closure point would give deficit $`-2`$ on a proper set, or a spanning set of size $`>2r`$. Minimality gives $`|T|=2q+1`$. Every $`2q`$-subset of $`T`$ spans $`T`$, so each $`T-x`$ is spanning and cyclic in $`M|T`$.
* **Branch B needs $`n\ge10`$.** I did not find this observation in the files. 3-connectivity gives $`\lambda(T)=q+r(E-T)-r\ge2`$, and $`r(E-T)\le|E-T|=r+c-2q-1`$. Hence $`c-q\ge3`$. Simplicity gives $`q\ge2`$. So $`c\ge5`$ and $`n\ge10`$. Exhaustive enumeration (below) confirms this for $`n\le8`$.
* **Local comparison (dense-word-lemmas).** I checked the case values:
  * $`4A-\sum A_x=q`$ when there is no atom;
  * the atom's rank when there is one atom;
  * $`0`$ when there are two or more disjoint atoms;
  * $`q-\sum z_j`$ when the atoms pairwise cover $`T`$.

**Numerical tests (mine, scratch, not bundled).** These use the bundled rank-table code of `checks/verify-quadratic-penultimate-small.py`.
1. **Exhaustive, all balanced matroids on $`n\le8`$ ($`r=3,4`$).** There were 978 matroids: 515 were 3-connected and all had two disjoint bases; 463 were not 3-connected. No 3-connected balanced matroid with a positively crowded proper subset exists in this range, which agrees with the bound above. Time 202 s.
2. **2-sum formula.** For all pairs of connected matroids on 3–5 elements (basepoint 0, 256 pairs), $`g_{M_1\oplus_2M_2}=g_{M_1}g_{M_2}/t`$ held. Time 20 s.
3. **Branch B and the dense-cut theorem on random GF($`p`$)-represented matroids.** Each example took $`2q+1`$ distinct points in a random $`q`$-space plus random further points ($`p\in\{5,7,11\}`$), keeping the simple 3-connected ones with a positively crowded proper subset. In each kept case I checked:
   * the structure of every minimal deficit $`-1`$ set;
   * crowding vanishing when the minimal deficit is at most $`-2`$;
   * $`g_{c-2}(M)\ge0`$;
   * $`4g_{c-2}(M)\ge\sum_{x\in T}g_{c-2}(M-x)`$;
   * $`4A(T)\ge\sum_xA(T-x)`$ and "all $`A_x=0\Rightarrow A=0`$", where $`A(T)=g_q((M|T)^+)`$ is computed from the free extension.

   Results, all with 0 failures:

   | Case | Tests | Time |
   |---|---|---|
   | $`(r,c,q)=(5,5,2)`$ | 121 | ≈ 5 min in total |
   | $`(6,5,2)`$ (unbalanced) | 8 | 70 s |
   | $`(6,6,3)`$ | 7 | 205 s |

   The inequality was strict in every case. These tests cover only one minimal dense set per example in a narrow random family. They are evidence, not proof.
4. **Witness.** I recomputed $`g_M=40t+216t^2+415t^3+369t^4+157t^5+27t^6+t^7`$ for the rank-seven binary witness of PRIORITY.md. It matches; time 38.5 s.

**The open gap** consists of the steps listed above as "proposed, not independently checked". In Branch A, the two-ray multiplicity formula and the packet and receiver bookkeeping are new geometric arguments. Errors in signs or in the bookkeeping could not be detected by the end-to-end tests at $`n\le8`$, because those matroids are all in Branch A and $`g_{r-2}\ge0`$ there is already known numerically. In Branch B, identity (I) $`J_F-C_F=2P_F`$ and the bound $`W_2\le0`$ are the delicate steps. AUDIT.md itself notes that individual $`P_F`$ can be $`\pm6`$.

**Other findings.**
* `deficit-one-packets.md` takes its ordinary-factor formula from AUDIT.md §A.2. A proof step therefore lives in the audit file.
* AUDIT.md cites scripts that are not bundled:
  * four dense-cut fixtures;
  * a 7,658-configuration dense-core multiplier script;
  * a two-bases replay.

## 3. Edge cases and hypotheses

* **Low rank.** At $`r=3`$ the target is $`g_1=\beta`$. At $`r=4`$ it is $`g_2`$ (P2a). At $`r=5`$ it is $`g_3`$ (P2c). So the balanced theorem is new only for $`r\ge6`$.
* **Overlap with the rank-six quartic (P2g).** At $`r=6`$ the target is $`g_4`$ at $`n=12`$, which is a case of the proposed rank-six quartic. Neither chain cites the other, so there is no circularity.
* **Branch B deletions.** Each $`M-x`$ ($`x\in T`$) has rank $`r`$ and corank $`c-1`$, and is connected (because $`M`$ is 3-connected). Its coefficient of degree $`c-2`$ is its nominal penultimate, so P2b applies.
* **Loops and coloops** give 0.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| P2b `proofs/penultimate.md`, `inputs/*` | deletions in Branch B; one- and two-ray formulas, specialization, receiver lifting | VERIFIED in this campaign (p2b) |
| P2k `proofs/crowding.md` | vanishing when the excess is at least 2 | VERIFIED in this campaign (p2k) |
| Berget–Fink arXiv:2412.11759 Thm E | top coefficients | as in p2b |
| FSS v2 arXiv:2411.19521v2 Thm 3.8, Lemma 4.1, §§8–10, §12 | flag formula, Delannoy grouping, balanced top | as in p2b and p2k; §12 scope checked via PRIORITY.md and p2b |
| Ferroni arXiv:2311.01397 | Delannoy word formula | not opened by me (p2d read the Schubert case) |
| Matroid union theorem | branch dichotomy | standard |

## 5. Prior work

**Queries.** I ran the same queries as for P2f and P2g (see p2f §5), plus:
* web searches for "g-polynomial matroid balanced rank equals corank", and for "two disjoint bases" / "antepenultimate" / "balanced matroid" combined with Speyer;
* the arXiv listing search "g-polynomial matroid", sorted by date, through submissions of 4 Dec 2026.

No result on the third-from-top coefficient for balanced matroids was found.

**Closest prior work:**
* FSS v2, 25 Mar 2026 08:35:28 UTC. §12 treats the balanced *top* coefficient; Thm 1.5 gives full positivity under connectivity of contractions.
* Gao–Xie, arXiv:2609.35550v1, 28 Sep 2026 16:25:02 UTC: split matroids.
* Wang, arXiv:2609.30597v1, 24 Sep 2026 22:20:12 UTC: paving matroids.
* Speyer 2009: representable in characteristic 0.

None of these contains the balanced antepenultimate statement. The bundled witness (rank seven, binary, two complementary bases) shows the proposed theorem reaches beyond them: its check reports disconnected contractions in both orientations, so it is outside FSS Thm 1.5. PRIORITY.md separates it from all three baselines. I did not independently re-derive the split and paving exclusions beyond the bundled check's output.

**Classification: NO-EARLIER-MATCH.** No matching record was found before 2 Dec 2026, between 2 Dec and 10 Dec 2026 07:26 UTC, or later. (As in p2g, I found no "Ferroni–Schröter–Speyer" preprint; the project builds on Fink–Shaw–Speyer.)

## 6. Reproducibility

The proposed proof uses no computation.
* **Bundled check.** `python3 -I checks/verify-balanced-novelty-witness.py` exits 0 in 0.06 s. It reports that the two complementary bases exist (True) and that no proper crowded set exists (False), and it checks the baseline exclusions. This is SANITY-ONLY: it confirms the witness is in Branch A and outside the baselines.
* **Scratch tests (§2).** Not bundled. The exhaustive run took 202 s; the random runs took at most 205 s each.
* **Not bundled.** The scripts cited in AUDIT.md ("Exact support and limitations"), so I could not replay them.

## 7. Changes made

* `903e825` [P2h] State the unchecked steps and prior work of the balanced antepenultimate chain:
  * `README.md`: campaign header; "Status of each part" (inputs, what was checked, the four unchecked step groups, scope of dense-cuts.md, unbundled scripts); "Prior work and what is new".
  * `AUDIT.md`: header saying the file is a dependency map, not a clearance.
  * `dense-cuts.md`: header noting that its theorem goes beyond the balanced case, is proposed, and holds vacuously for $`n\le9`$.
* (this report) [P2h] Add review report

## 8. Open gaps and coordinator requests

**Open gap.** No one has independently checked the local steps of both branches: the two-ray multiplicities, the packet cancellations and receiver lifting in Branch A, and the word identities (I), (II) and $`W_2\le0`$ in Branch B. The balanced theorem and the dense-cut theorem remain proposed.

**Requests:**
1. **RANKING.md row 203 (P2h).** Replace "Documents local reductions; specialization and other proof obligations remain. No theorem for all balanced matroids is claimed." with: "Proposes nonnegativity of the coefficient of t^(r−2) for every matroid with rank = corank = r ≥ 3, through a two-disjoint-bases branch and a dense-cut branch. The connectivity reduction and branch structure check out, and the dense-cut inequality passed all numerical tests. The local two-ray, packet and word-count steps have not been independently checked (listed in balanced/README.md)."
2. **CORRECTIONS.md**, balanced row. After "Does not extend by itself to unequal ranks or coranks." add: "balanced/dense-cuts.md separately proposes the 3-connected crowded case with corank c ≤ r (coefficient of t^(c−2)); that statement is also uncleared."
3. **ARCHIVE-REQUESTS.md §F.** Add a row for `balanced/AUDIT.md` ("Exact support and limitations"): "four dense-cut fixtures (nested series, invalid closure, signed saturated direct sum, atomic boundary), the dense-core multiplier script (7,658 configurations) and the two-bases receiver-cell replay". Status: no script bundled.
4. **PRIORITY.md**, "Balanced antepenultimate" section. Optionally add at the end: "For rank r ≤ 5 the balanced statement is already covered by β, the quadratic and the low-rank cubic; it is new only for r ≥ 6, and at r = 6 it is a case of the proposed rank-six quartic."
5. **Rank.** 203 is appropriate for a proposed, uncleared chain. If the steps are cleared later, the result would be new for all balanced matroids with $`r\ge7`$ (and at $`r=6`$ it would clear that case of the quartic).
