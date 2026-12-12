---
id: P2f
rank: 117
path: projects/speyer-g-polynomial-and-panzer-n2/structured-short-circuit/README.md
date: 2026-12-12
verdict: SCOPE-CHANGED
correctness_basis: targeted read
scope_change: the disjoint-minimum-rank-cocircuit and independent-attachment theorems are now stated as conditional on the mixed Chern comparison of the rank-six folder (which lists its own open obligations); register marks uniform-core, nullity-two and three-short-circuit triangle positivity as consequences of known theorems
prior_work: NEW-EXTENSION — paving-deletion inequality extends Gao–Xie 2026 Thm 1.2 (split parents); uniform-core, nullity-two (connected core) and three-short-circuit triangle positivity are KNOWN-RESULT consequences of FSS v2 Thm 1.5 (dual) + Berget–Fink Thm E
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 1
open_gaps: 1
confidence: medium (short-circuit folder); low (cocircuit and interface notes, read for statement and coherence only)
depends_on: P2a (quadratic identity (1) and marked equality), P2c (low-rank.md, after repair); FSS v2 Thms 1.5, 3.6, 3.8, Lemma 4.1, Cor 3.9; Berget–Fink Thm E and Lemma 4.10; Wang 2026 and Gao–Xie 2026 (paving/split base case); rank-two-receiver-bridge.md cites a P2g file (mixed Chern comparison)
summary: No mathematical error was found in the parts read, but three positivity statements are short consequences of FSS v2 Theorem 1.5 on the dual. The three-short-circuit theorem depended on the uncleared rank-six chain (repaired via low-rank.md). Two cocircuit theorems rest on a mixed Chern comparison whose source file lists open obligations. Many cited replays are not bundled.
---

## 1. Statement reviewed

**Files in the group.** The ranking row links `structured-short-circuit/README.md` and describes "paving deletion, short-circuit configurations and cocircuit/interface criteria". The project README pairs that register with `structured-interfaces/README.md` ("Cocircuit and interface proofs"). The group is therefore these two folders:

* `structured-short-circuit/`: `README.md`, `paving-deletion.md`, `mixed-terminals.md`, `aligned-intervals.md`, `forest.md`, `uniform-core.md`, `nullity-two-core.md`, `laminar-closures.md`, `three-short-circuits.md`, `spanning-overlap-peeling.md`, `uniform-peeling-hybrid.md`.
* `structured-interfaces/`: `README.md`, `near-spanning-cocircuits.md`, `high-girth.md`, `speyer-all-rank-disjoint-minimum-rank-cocircuits-2026-12-03.md`, `speyer-all-rank-independent-cocircuit-attachments-2026-12-03.md`, `rank-two-receiver-bridge.md`, `shared-receiver-accounting.md`, `specialization-for-receivers.md`, the three `speyer-projective-*` notes, `speyer-nonpappus-interface-beyond-standard-criteria-2026-12-04.md`, `nonpappus-construction.md`.

`structured-abstract/` is **not** in this group. The project README lists it next to `exact-tools/`, and the P2i ranking row ("conditional abstract gluing tools") describes it. I did not review it.

**Theorems.** "Short circuit" means a circuit with fewer than $`r(M)`$ elements, and $`g`$ is in the FSS normalisation.

| File | Statement |
|---|---|
| paving-deletion | Let $`e`$ be neither a loop nor a coloop, with $`N=M\setminus e`$ and $`K=M/e`$ connected and each having at least 2 elements. If $`N`$ is paving, then $`g_M\ge g_N+g_K`$ coefficientwise. |
| mixed-terminals §1 | If $`T`$ is connected and $`N`$ is a connected spanning restriction, then $`\omega(T)\ge\omega(N)`$. |
| mixed-terminals §2 | Signed terminal formula for $`g_i(P)-g_i(N)-g_i(K)`$, $`2\le i\le r`$. If $`N/F`$ is connected for all proper $`K`$-flats $`F`$, the marked inequality holds. |
| forest | If the short-circuit intersection graph is a forest, then $`g_M\ge0`$. |
| uniform-core | If $`M\vert U`$ is uniform, where $`U`$ is the union of the short circuits, then $`g_M\ge0`$. The marked inequality also holds for every mark in $`U`$. |
| nullity-two | If $`\vert U\vert -r(U)\le2`$, then $`g_M\ge0`$. |
| laminar | If the short-circuit closures are laminar, or more generally lie in disjoint laminar blocks of rank $`\le r-2`$, then $`g_M\ge0`$. |
| three-short | If $`M`$ has at most three short circuits, then $`g_M\ge0`$. |
| peeling | Under conditions (1) and (2) on intersecting pairs and peelability, $`g_M\ge0`$. |
| hybrid | A uniform block plus a peelable outside family gives $`g_M\ge0`$. |
| near-spanning | If every cocircuit has rank $`\ge r-1`$, then $`g_M\ge0`$. |
| disjoint min-rank cocircuits | If $`r\ge5`$, every cocircuit has rank $`\ge r-2`$, and the rank-$`(r-2)`$ cocircuits are pairwise disjoint, then $`g_M\ge0`$. |
| independent attachments | If $`r\ge6`$ and every cocircuit has rank $`\ge r-2`$, then hypotheses 1–3 give $`g_i\ge0`$ for a fixed $`3\le i<r`$. |
| high-girth | If $`2(g-1)>r`$, then $`g_M\ge0`$. The file itself states this is a consequence of known theorems. |
| projective notes | The marked correction is nonnegative on specified two-ticket families; the affine-switch note gives a signed identity only. |
| non-Pappus | One finite witness lies outside three criteria. |

The source question is Speyer's conjecture (Speyer 2009; FSS v2 Conjecture 1.2): $`g_M\in\mathbb Z_{\ge0}[t]`$ for every matroid $`M`$. These are class results; none claims the conjecture.

**Register.** The register (the two READMEs) separated these items correctly as positivity proofs, the prior-theorem consequence (high girth), signed identities only (affine switch) and finite witnesses (non-Pappus). It already said that paving-deletion positivity is a consequence of known results. It did **not** say this for uniform-core, nullity-two or the three-short-circuit triangle case (§5). It also did not say that `three-short-circuits.md` rested on the proposed rank-six chain (§2). Both points are now corrected in the files.

It also presented the disjoint-minimum-rank-cocircuit and independent-attachment theorems as proved ("Checked proof, 3 December 2026"). Both go through `rank-two-receiver-bridge.md`, which imports the mixed Chern comparison $`B(U,V)\ge B(U-e,V-e)+B(U-e,V/e)`$ from `rank-six/speyer-all-rank-penultimate-large-cocircuits-2026-12-03.md`. That P2g file lists **open obligations (i)–(iii)** for exactly this step, and the rank-six update addresses them only "at draft level". The two theorems are therefore conditional on that comparison. This is now marked as an open gap in both files and in `structured-interfaces/README.md` (**scope change**).

## 2. Correctness

**Read in full:**
* `paving-deletion.md`. I checked the reduction to the cubic: contraction by a flat preserves paving; a coloopless paving matroid of rank $`\ge3`$ is connected; at a defect-one terminal of rank $`r-2`$, $`F`$ is independent, so the lower intervals are free and force $`i=3`$. I checked the circuit-hyperplane construction from $`X`$, the charge-one computation ($`c_j(\mathcal S^*)=\alpha^j`$ on $`U_{r-1,r}`$) and the exterior-ray argument. The two-parallelism-relation step and the mixed-beta transversality were read for coherence.
* `forest.md`, `uniform-core.md`, `nullity-two-core.md` (including the fractional certificate; I rechecked $`2+(r-2)(r-1)/(r+1)\le r-1`$ for $`r\ge5`$) and `three-short-circuits.md`.
* `aligned-intervals.md`: the degree count for mixed intervals and the banded path bound.

**Read for coherence:**
* `mixed-terminals.md`. I checked the identification with P2a's identity (1), the use of FSS Lemma 4.1 and Cor 3.9, and the terminal case split. The external-activity homology injection in §1 was not checked against Berget–Fink's definitions.
* `laminar-closures.md`, `spanning-overlap-peeling.md`, `uniform-peeling-hybrid.md`.

**Read for statement, scope and dependencies only:** all `structured-interfaces` notes. The disjoint-cocircuit and attachment proofs, receiver accounting and specialization are long working proofs. I did not check them step by step.

**Issue found and repaired.** `three-short-circuits.md` §1 took "matroids of rank at most six" from `rank-six/rank-six-audit-map.md`. That chain is the *proposed, uncleared* rank-six quartic (P2g), so the theorem as written was conditional on an unproved result. The repair, written in place:
* Use `proofs/low-rank.md` (P2c, VERIFIED) for rank $`\le5`$.
* The argument of §§2–3 uses rank only through the nullity-two fractional certificate, which needs $`r\ge5`$, so it runs unchanged for $`r\ge6`$. I re-read §§2–3 for any other use of "rank at least seven" and found none.
* In any case, the triangle case also follows from known theorems (§5).

**Computations (scratch, not bundled; they reuse the bundled `checks/verify-quadratic-penultimate-small.py`):**
* **mixed-terminals §1.** $`\omega(M)\ge\omega(M\setminus e)`$ for every connected $`M`$ with a connected same-rank deletion, $`n\le7`$: 886 pairs, 0 failures (11 s).
* **Mixed Chern comparison** used by `rank-two-receiver-bridge.md`: $`B(U,V)\ge B(U-e,V-e)+B(U-e,V/e)`$ with $`B(U,V)=\deg(c_{r(V)-1}(\mathcal Q_U)\cap\mathrm{Berg}(V))`$.
  * I first checked $`B(N,N)=A(N)=\omega(N^+)`$ on 97 matroids.
  * I then checked the inequality on all elementary strong quotients $`U=W\setminus p`$, $`V=W/p`$ with $`|W|\le7`$, and every right nonloop $`e`$ whose deletion preserves both ranks: 6074 cases, 0 failures (5340 with equality), 108 s.
* **Vámos witness** (`checks/verify-vamos-paving-deletion.py`, 9 elements):
  * $`g_M=22t+41t^2+24t^3+4t^4`$;
  * $`g_N=15t+25t^2+12t^3+t^4`$;
  * $`g_K=7t+9t^2+3t^3`$;
  * the correction $`7t^2+9t^3+3t^4`$ is nonnegative, as the theorem predicts.
* **Known-criterion lemma (§5).** Over all simple, coloopless matroids of rank $`\ge3`$ with $`n\le8`$ that have a short circuit, I checked that every nonempty cyclic restriction is connected in each of three classes:
  * uniform core: 237 matroids;
  * pairwise intersecting short circuits (at most one, two intersecting, or the triangle case): 365;
  * nullity-two with connected core: 332.

  There were 0 failures (212 s, mostly enumeration). 63 matroids in the sample fail the dual criterion, all outside these three classes.

## 3. Edge cases and hypotheses

* Rank $`\le2`$ and corank $`\le2`$ are known.
* Loops and coloops give zero.
* Simplification: parallel pairs are short circuits. Uniform-core with $`s\ge2`$ forces simplicity; with $`s=1`$ the simplification is paving.
* The paving-deletion theorem needs both minors connected and $`r\ge3`$. Rank 2 is covered by the known rank-two formula, but the file does not say so explicitly.
* The forest theorem's leaf mark requires a point of $`C`$ outside its neighbour, which exists because circuits are incomparable.
* `spanning-overlap-peeling.md` calls itself "still conditional"; it means class-restricted, not dependent on an unproved statement.

## 4. Cited results

| Citation | Used for | How verified |
|---|---|---|
| FSS arXiv:2411.19521v2 (v2 25 Mar 2026 08:35:28 UTC), Thm 1.5 | known-criterion deduction | opened (HTML); statement quoted: ω ≥ 0 on minors and M/F connected for all proper flats F |
| FSS v2 Thms 3.6, 3.8, Lemma 4.1, Cor 3.9 | signed terminal formula | as checked in p2a/p2b/p2k; not reopened |
| Berget–Fink arXiv:2412.11759 (v1 16 Dec 2024 13:23:45 UTC; v2 25 Mar 2025) Thm E, Lemma 4.10 | ω ≥ 0; external activity | Thm E as in p2b; Lemma 4.10 not opened |
| Gao–Xie arXiv:2609.35550v1 (28 Sep 2026 16:25:02 UTC) Thms 1.1, 1.2, §2.1 | split positivity; deletion–contraction identity for split parents | opened (HTML); statements read |
| Wang arXiv:2609.30597v1 (24 Sep 2026 22:20:12 UTC) | paving positivity | abstract page opened |
| Bérczi et al. (cited via Gao–Xie §2.1) | connected split ⇔ proper cyclic flats pairwise incomparable | as quoted by Gao–Xie; original not opened |
| P2a `quadratic.md` identity (1), §2 marked equality | mixed formula; disconnected-minor case | VERIFIED in p2a |
| P2c `low-rank.md` | rank ≤ 5 base (after repair) | VERIFIED in p2c |
| `rank-six/speyer-all-rank-penultimate-large-cocircuits-2026-12-03.md` | mixed Chern comparison (receiver bridge) | P2g file, not cleared; the inequality was tested numerically (§2) |
| Fife–Oxley arXiv:1606.08354 | laminar matroids | not opened |
| Fujishige 1984; Fink–Speyer 2012 §9 | g-polymatroid intersection; series connection | not reopened (Fink–Speyer checked in p2a) |

## 5. Prior work

**Queries.**
* arXiv listing search "g-polynomial matroid" (newest first, 50 results). The arXiv API was rate-limited (HTTP 429) throughout.
* Web: "Speyer g-polynomial matroid nonnegativity short circuits paving 2026 arXiv"; "g-polynomial matroid Speyer conjecture positivity rank six / balanced / deletion-contraction 2026"; "mathoverflow Speyer g-polynomial matroid nonnegative coefficients conjecture" (no MathOverflow thread found).
* Zenodo API: `title:Speyer`, `description:"Speyer"`, `"Speyer g-polynomial"`, `speyer AND matroid`, `"omega invariant" AND matroid`, `"g-polynomial" AND matroid`, `"short circuits" AND matroid`, `paving AND matroid AND Speyer`, `balanced AND matroid AND Speyer`, `2411.19521`. The only matroid hit is 25037532 (Z-polynomials, unrelated). Record 24614095 "The Speyer Inequality for All Matrix Sizes" concerns a different Speyer.
* The newest relevant arXiv items are still Gao–Xie and Wang (Sept 2026). Faustini–Nepal arXiv:2611.37780 (27 Nov 2026 17:17:53 UTC) concerns deletion formulas for Chow/KL-type invariants, not $`g`$.

**Classification by statement.**
* **Paving deletion: NEW-EXTENSION.**
  * Gao–Xie Thm 1.2 gives $`g_M-g_{M\setminus e}-g_{M/e}=t\,g_N\ge0`$ for connected split $`M`$ with connected minors. So the inequality is known for split (in particular paving) parents.
  * The note needs only a paving deletion. The bundled Vámos witness has a connected, non-split parent: nested proper cyclic flats, checked by the script. Its correction is nonnegative.
  * The project already recorded that positivity of such $`M`$ follows from FSS (dual) and that the witness is not beyond FSS.
* **Uniform core, nullity two, triangle case of three short circuits: positivity is KNOWN-RESULT.**
  * It follows by a few-line deduction from FSS v2 Theorem 1.5 applied to $`M^*`$ together with Berget–Fink Theorem E (both before 2 Dec 2026).
  * The deduction, now written in the register: in a simple matroid, a disconnected cyclic restriction needs two skew cyclic parts that both contain short circuits. A part without one has rank $`\ge r-1`$, and any nonempty cyclic part has rank $`\ge2`$.
  * In these classes the short circuits that could be skew are forced into one connected restriction.
  * This is the same argument PRIORITY.md uses for paving deletion and high girth, so the gap was one of register wording, not mathematics.
  * The new content of these notes is the marked inequality at the chosen marks.
* **Forest, laminar, peeling, hybrid: NO-EARLIER-MATCH** for the classes as stated. Their members without two skew short-circuit-bearing cyclic sets are covered by the same deduction.
  * No explicit member was exhibited outside split, characteristic-zero representable and both FSS orientations simultaneously.
  * The project's PRIORITY.md says the same.
  * I did not construct one.
* **Near-spanning cocircuits: NO-EARLIER-MATCH.**
  * PRIORITY.md gives an unbounded binary family $`\mathrm{PG}(r-1,2)\vert(H_1\cup H_2)`$ outside FSS in both orientations, not split, with a Fano restriction.
  * I checked the two FSS failures and the cocircuit bound by hand. I did not machine-check the non-split claim.
* **Disjoint-cocircuit and attachment theorems: NO-EARLIER-MATCH.** The attachment family has nested cyclic flats and a Fano minor (not machine-checked by me).
* **High girth: KNOWN-RESULT consequence**, already stated so in its file.
* **Projective families: absolute positivity known.** They are characteristic-zero representable, as the README says; the marked inequality was not found elsewhere.

This is a negative search, not a priority certificate.

## 6. Reproducibility

No proof in the group relies on computation.

* `python3 -I checks/verify-vamos-paving-deletion.py`: exit 0, 0.16 s. Output: "Vámos principal extension: paving deletion; connected contraction; nested proper cyclic flats. Disconnected proper-flat contraction witnesses, primal and dual: None None". It checks the witness's structural claims, not the inequality. I computed the inequality separately (§2).
* Not bundled:
  * the README's "fresh exact replays" (12 cubic examples, 56 circuit-hyperplane fixtures, rank-table checks);
  * `verify_spanning_short_circuit_triangle.py` (peeling note);
  * the six `shore-checks/…` scripts cited from `structured-interfaces`. Their relative links point to a nonexistent `structured-interfaces/shore-checks/`, and none of them is in `rank-seven-conditional/shore-checks/`.

  These are now noted in both READMEs.
* My scratch checks (§2) are not bundled. They are SANITY-ONLY and reuse the bundled localization code.

## 7. Changes made

* `8b1621e` [P2f] Credit known criteria and repair the rank-six base case:
  * register section "Prior work and what is new" with the known-criterion lemma;
  * prior-work notes in `uniform-core.md` and `nullity-two-core.md`;
  * the repair note in `three-short-circuits.md`;
  * Wang/Gao–Xie citations for the paving and split base cases in `forest.md`, `laminar-closures.md` and `spanning-overlap-peeling.md`;
  * the unbundled-scripts note in `structured-interfaces/README.md`.
* (this report) [P2f] Add review report

## 8. Open gaps and coordinator requests

Open gap (dependency): the disjoint-minimum-rank-cocircuit and independent-attachment theorems are conditional on the mixed Chern comparison in the rank-six folder (obligations (i)–(iii) there). Closing that comparison, which is also needed by P2g, would clear both. No other open gap was found in what was read. The cocircuit and interface proofs were not refereed step by step (confidence low there).

1. **RANKING.md row 117 (P2f).** Replace the blurb text after the link with: "Groups paving deletion, short-circuit configurations and cocircuit/interface criteria. Positivity for uniform cores, nullity-two cores and three pairwise intersecting short circuits follows from Fink–Shaw–Speyer v2 Thm 1.5 on the dual with omega nonnegativity; the new parts there are marked deletion–contraction inequalities. The paving-deletion inequality extends Gao–Xie's split-parent identity."
2. **CORRECTIONS.md**, row "Broad short circuits and cocircuits". Append: "Positivity in the uniform-core, connected nullity-two and three-pairwise-intersecting cases is a consequence of the corrected Fink–Shaw–Speyer criterion on the dual; the three-short-circuit proof no longer uses the proposed rank-six chain. The disjoint-minimum-rank-cocircuit and independent-attachment theorems are conditional on the mixed Chern comparison of the rank-six folder."
3. **PRIORITY.md**, section "Short-circuit proof families". After "Paving, split, representable, and $`2(g-1)>r`$ subcases are likewise existing coverage." insert: "The same dual Fink–Shaw–Speyer deduction covers every simple matroid in which no two skew cyclic sets both contain short circuits; in particular uniform cores, connected nullity-two cores and three pairwise intersecting short circuits."
4. **ARCHIVE-REQUESTS.md §F.** Add rows:
   * `structured-short-circuit/README.md`: "Fresh exact replays passed the 12 paving-deletion cubic examples in ranks four through six, the 56 live circuit-hyperplane fixtures (24 with disconnected restriction after contraction), and the structural rank-table checks of the uniform-core, nullity-two and laminar examples." Status: not bundled.
   * `verify_spanning_short_circuit_triangle.py` (peeling note): not bundled.
   * The six `structured-interfaces` `shore-checks/…` scripts listed in that README: not bundled; links broken.
5. **README register row** (project README, "Cocircuit and interface proofs" link line): no change needed. VERIFICATION.md "Completed follow-up checks", third bullet: after "use the repaired canonical-cut plus two-hyperplane receiver proof." add "That receiver proof uses the mixed Chern comparison whose obligations are listed as open in the rank-six folder, so these two theorems are conditional on it."
6. **Cross-entry dependency.** `structured-interfaces/rank-two-receiver-bridge.md` (used by the disjoint-cocircuit and attachment theorems) relies on the mixed Chern comparison in a P2g file. It tested clean (6074 cases), but it is only as cleared as P2g.
7. **Rank.** 117 is reasonable. Three of the positivity headlines reduce to known results, but the group still contains new marked inequalities and several unbounded classes (forest, laminar, near-spanning) with no earlier match.
